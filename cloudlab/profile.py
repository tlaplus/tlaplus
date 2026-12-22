"""CloudLab profile: one master and N workers for distributed TLA+ mutation campaigns.

The master clones the repository, builds the engine, copies the build to every worker,
splits each spec's mutants into batches and dispatches them; each worker runs its batches
(campaign + follow-up analysis) and the master collects and merges the results.
Instructions: README.md, section "Running the evaluation on CloudLab".

Nodes: master, worker1 .. workerN, on one experiment LAN, all of the same hardware type.
Every node gets a user `mt` with the experiment's SSH key (so the master can reach the
workers), Java 17, ant, Python 3, git and rsync, and scratch space at /mydata.
Setup log: /var/log/mt-setup.log; setup is finished when /mydata/mt/.setup-done exists.
"""

import base64
import shlex

import geni.portal as portal
import geni.rspec.pg as pg

# Node setup, run as root at every boot (idempotent).
# Arguments: ROLE WORKERS SLOTS HEAP REPO REF
SETUP = r"""#!/bin/bash
exec >> /var/log/mt-setup.log 2>&1
set -x
ROLE="$1"; WORKERS="$2"; SLOTS="$3"; HEAP="$4"; REPO="$5"; REF="$6"
export DEBIAN_FRONTEND=noninteractive

for i in 1 2 3; do
  apt-get update -y && apt-get install -y openjdk-17-jdk-headless ant python3 git rsync tmux && break
  sleep 20
done

id mt >/dev/null 2>&1 || useradd -m -s /bin/bash mt
install -d -o mt -g mt -m 700 /home/mt/.ssh
if [ ! -s /home/mt/.ssh/id_rsa ]; then
  geni-get key > /home/mt/.ssh/id_rsa
  chmod 600 /home/mt/.ssh/id_rsa
  ssh-keygen -y -f /home/mt/.ssh/id_rsa > /home/mt/.ssh/id_rsa.pub
fi
touch /home/mt/.ssh/authorized_keys
grep -qxF "$(cat /home/mt/.ssh/id_rsa.pub)" /home/mt/.ssh/authorized_keys || \
  cat /home/mt/.ssh/id_rsa.pub >> /home/mt/.ssh/authorized_keys
printf 'Host *\n  StrictHostKeyChecking no\n  UserKnownHostsFile /dev/null\n  LogLevel ERROR\n  ServerAliveInterval 60\n' \
  > /home/mt/.ssh/config
chown -R mt:mt /home/mt/.ssh
chmod 600 /home/mt/.ssh/authorized_keys /home/mt/.ssh/config

mkdir -p /mydata/mt
chown mt:mt /mydata/mt

if [ "$ROLE" = master ]; then
  if [ ! -f /mydata/mt/cluster.json ]; then
    # Fully qualified names (worker1.<experiment>.<project>.<site>.cloudlab.us) resolve via DNS.
    DOMAIN="$(hostname -f | cut -d. -f2-)"
    W=""
    for i in $(seq 1 "$WORKERS"); do W="$W\"worker$i${DOMAIN:+.$DOMAIN}\","; done
    cat > /mydata/mt/cluster.json <<EOF
{"workers": [${W%,}], "root": "/mydata/mt", "slots": $SLOTS, "heap_mb": $HEAP,
 "repo": "$REPO", "ref": "$REF"}
EOF
    chown mt:mt /mydata/mt/cluster.json
  fi
  if [ ! -d /mydata/mt/repo/.git ]; then
    sudo -u mt git clone "$REPO" /mydata/mt/repo && sudo -u mt git -C /mydata/mt/repo checkout "$REF"
  fi
fi
touch /mydata/mt/.setup-done
"""

pc = portal.Context()
pc.defineParameter("workers", "Number of worker nodes (n)", portal.ParameterType.INTEGER, 4)
pc.defineParameter("hwtype", "Node type (same for master and workers)", portal.ParameterType.NODETYPE,
                   "r6615", longDescription="r6615 (Clemson, 32 cores, 192 GB) is recommended; "
                   "c6525-25g (Utah, 16 cores, 128 GB) is the fallback. Use one type for all nodes: "
                   "timeouts are wall-clock.")
pc.defineParameter("image", "Disk image", portal.ParameterType.IMAGE,
                   "urn:publicid:IDN+emulab.net+image+emulab-ops//UBUNTU22-64-STD")
pc.defineParameter("repo", "Git repository (public, HTTPS)", portal.ParameterType.STRING,
                   "https://github.com/forselab/tlaplus-spec-transformer.git")
pc.defineParameter("ref", "Branch, tag or commit to evaluate", portal.ParameterType.STRING, "transformer-develop")
pc.defineParameter("slots", "TLC processes per worker (0 = one per core)", portal.ParameterType.INTEGER, 0)
pc.defineParameter("heap", "Java heap per TLC process (MB)", portal.ParameterType.INTEGER, 1024,
                   longDescription="Measured need: at most 256 MB heap / 389 MB RSS (CrdbParallelCommits "
                   "with state collection); 1024 MB leaves 4x headroom.")
pc.defineParameter("disk", "Scratch space per node at /mydata (GB)", portal.ParameterType.INTEGER, 100)
params = pc.bindParameters()

if params.workers < 1:
    pc.reportError(portal.ParameterError("At least one worker is required.", ["workers"]))
if params.heap < 256:
    pc.reportError(portal.ParameterError("The heap must be at least 256 MB.", ["heap"]))
for name in ("repo", "ref"):
    value = str(getattr(params, name))
    if not value.strip() or any(c.isspace() for c in value):
        pc.reportError(portal.ParameterError("Must be non-empty and contain no spaces.", [name]))
pc.verifyParameters()

request = pc.makeRequestRSpec()
lan = request.LAN("lan")
lan.best_effort = True
lan.vlan_tagging = True

script = base64.b64encode(SETUP.encode()).decode()
for i, name in enumerate(["master"] + ["worker%d" % k for k in range(1, params.workers + 1)]):
    node = request.RawPC(name)
    node.hardware_type = params.hwtype
    node.disk_image = params.image
    lan.addInterface(node.addInterface("if1"))
    bs = node.Blockstore(name + "-bs", "/mydata")
    bs.size = "%dGB" % params.disk
    role = "master" if i == 0 else "worker"
    args = " ".join(shlex.quote(str(a)) for a in
                    (role, params.workers, params.slots, params.heap, params.repo, params.ref))
    node.addService(pg.Execute(shell="bash", command="echo %s | base64 -d > /tmp/mt-setup.sh && "
                                                     "sudo bash /tmp/mt-setup.sh %s" % (script, args)))

pc.printRequestRSpec(request)

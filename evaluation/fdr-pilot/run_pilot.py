"""FDR pilot: run original + labelled mutants with TLC state dumps, project onto annotated outcomes."""
import csv,json,os,re,subprocess,sys,tempfile,shutil,itertools,hashlib
from concurrent.futures import ThreadPoolExecutor
HERE=os.path.dirname(os.path.abspath(__file__)); REPO=os.path.abspath(HERE+'/../..')
sys.path.insert(0,HERE); import tla_dump as td
D=REPO+'/tlatools/org.lamport.tlatools/dist'; CP=D+'/mutation-tools.jar:'+D+'/tla2tools.jar'
CORPUS={e['name']:e for e in (lambda d:d['specs'] if 'specs' in d else d['corpus'])(json.load(open(REPO+'/configs/corpus.json')))}
ANN={k:v for k,v in json.load(open(HERE+'/annotations.json')).items() if not k.startswith('_')}
LABELS=os.path.expanduser('~/.copilot/session-state/7ba73a5f-aff6-46fb-9ffa-f76fd40f68b5/files/statecount-vs-label/joined.csv')
WORK='/tmp/fdr-pilot'
def tlc_cmd(spec,dump,mut_key=None,sel=None,csvout=None,md=None):
    e=CORPUS[spec]; s=e['tla'][:-4]
    if mut_key is None:
        return ['java','-XX:+UseParallelGC','-cp',CP,'tlc2.TLC','-workers','1','-noTE','-metadir',md,'-dump',dump,'-config',e['cfg'],s]
    return ['java','-XX:+UseParallelGC','-cp',CP,'tlc2.tool.TransformingTLC','--all-operators','--run-campaign','--no-baseline',
            '--timeout','900','--csv-out',csvout,'--select-sites',sel,'-workers','1','-noTE','-metadir',md,'-dump',dump,'-config',e['cfg'],s]
def run(spec,tag,mut_key=None):
    w=f'{WORK}/{spec}/{tag}'; shutil.rmtree(w,ignore_errors=True); os.makedirs(w)
    sel=w+'/sel.txt'; csvout=w+'/out.csv'
    if mut_key: open(sel,'w').write(mut_key+'\n')
    p=subprocess.run(tlc_cmd(spec,w+'/st',mut_key,sel,csvout,w+'/md'),cwd=REPO,capture_output=True,text=True)
    open(w+'/log.txt','w').write(p.stdout+p.stderr)
    res={'dump':w+'/st.dump'}
    if mut_key:
        rows=list(csv.DictReader(open(csvout))) if os.path.exists(csvout) else []
        res['outcome']=rows[0]['outcome'] if rows else 'NO-ROW'; res['distinct']=int(rows[0]['distinct_states']) if rows and rows[0]['distinct_states'] not in('','-1') else None
    else:
        m=re.findall(r'(\d+) distinct states found',p.stdout); res['outcome']='BASE'; res['distinct']=int(m[-1]) if m else None
    return res
if __name__=='__main__':
    stage=sys.argv[1]
    if stage=='orig':
        specs=[s for s in ANN]
        with ThreadPoolExecutor(4) as ex:
            for s,r in zip(specs,ex.map(lambda s:run(s,'orig'),specs)):
                n=sum(1 for _ in td.states(r['dump'])) if os.path.exists(r['dump']) else None
                print(f'{s:18} distinct={r["distinct"]} parsed={n}',flush=True)

import re,sys,json,collections,pickle,os
TOK=re.compile(r'\s*(<<|>>|\|->|:>|@@|\.\.|\\o|[\[\]\(\)\{\},]|"(?:[^"\\]|\\.)*"|-?\d+|[A-Za-z_][A-Za-z0-9_]*)')
def toks(s):
    pos=0;out=[]
    while pos<len(s):
        m=TOK.match(s,pos)
        if not m:
            if s[pos:].strip()=='' : break
            raise ValueError(s[pos:pos+40])
        out.append(m.group(1));pos=m.end()
    return out
class P:
    def __init__(s,t): s.t=t;s.i=0
    def pk(s): return s.t[s.i] if s.i<len(s.t) else None
    def nx(s): s.i+=1; return s.t[s.i-1]
    def val(s):
        t=s.nx()
        if t=='<<':
            xs=[]
            while s.pk()!='>>':
                xs.append(s.val())
                if s.pk()==',': s.nx()
            s.nx(); return ('seq',tuple(xs))
        if t=='{':
            xs=[]
            while s.pk()!='}':
                xs.append(s.val())
                if s.pk()==',': s.nx()
            s.nx(); return ('set',frozenset(xs))
        if t=='[':
            items=[]
            while s.pk()!=']':
                k=s.nx(); assert s.nx()=='|->'; items.append((k,s.val()))
                if s.pk()==',': s.nx()
            s.nx(); return ('rec',tuple(sorted(items)))
        if t=='(':
            v=s.val()
            if s.pk()==':>':
                items=[]
                s.nx(); items.append((v,s.val()))
                while s.pk()=='@@':
                    s.nx(); k=s.val(); assert s.nx()==':>'; items.append((k,s.val()))
                assert s.nx()==')'; return ('fun',tuple(sorted(items,key=repr)))
            assert s.nx()==')'; return v
        if self_is_num(t) and s.pk()=='..':
            s.nx(); hi=s.nx(); return ('set',frozenset(('at',str(i)) for i in range(int(t),int(hi)+1)))
        return ('at',t)
def self_is_num(t): return t.lstrip('-').isdigit()
def states(fn):
    cur=[]
    for line in open(fn):
        if line.startswith('State '):
            if cur: yield parse(''.join(cur))
            cur=[]
        elif line.strip(): cur.append(line)
    if cur: yield parse(''.join(cur))
def parse(txt):
    parts=re.split(r'(?m)^/\\ ',txt); st={}
    for p in parts:
        if not p.strip(): continue
        name,rest=p.split('=',1); pr=P(toks(rest)); st[name.strip()]=pr.val()
    return tuple(sorted(st.items()))
def procs_of(S):
    # process ids = keys of fun-valued top-level vars that are atoms (model values)
    ids=set()
    for name,v in S:
        if v[0]=='fun':
            for k,_ in v[1]:
                if k[0]=='at' and not k[1].isdigit() and k[1] not in('TRUE','FALSE'): ids.add(k[1])
    return ids
def flat(v,path,out):
    if v[0] in('rec','fun'):
        for k,x in v[1]: flat(x,path+(k[1] if isinstance(k,tuple) and k[0]=='at' else (k if isinstance(k,str) else repr(k)),),out)
    elif v[0]=='seq':
        out.append((path+('#len',),len(v[1])))
        for i,x in enumerate(v[1]): flat(x,path+(i+1,),out)
    elif v[0]=='set':
        out.append((path+('#card',),len(v[1])))
        for x in v[1]: out.append((path+('∋',),x))
    else: out.append((path,v[1]))
def has_ids(x,ids):
    s=repr(x); return [p for p in ids if "'"+p+"'" in s]
def subst(x,p):
    return eval(repr(x).replace("'"+p+"'","'*'"))
def decompose(S,ids):
    atoms=[];[flat(v,(n,),atoms) for n,v in S]
    loc=collections.defaultdict(list);glob=[]
    for path,val in atoms:
        hit=[p for p in ids if p in path] or has_ids(val,ids)
        if len(hit)==1:
            p=hit[0]; loc[p].append((tuple('*' if c==p else c for c in path), subst(val,p) if has_ids(val,ids) else val))
        else: glob.append((path,val))
    L={p:frozenset(loc[p]) for p in ids}
    return L,frozenset(glob),atoms
def load(fn):
    return set(states(fn))

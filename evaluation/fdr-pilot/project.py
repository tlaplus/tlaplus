import re,os,itertools,json
from run_pilot import CORPUS,REPO
def _defs_text(spec):
    tla=REPO+'/'+CORPUS[spec]['tla']; t=open(tla).read()
    for m in re.findall(r'EXTENDS\s+([^\n]*)',t):
        for mod in re.findall(r'\w+',m):
            f=os.path.join(os.path.dirname(tla),mod+'.tla')
            if os.path.exists(f): t+='\n'+open(f).read()
    return t
def sym_sets(spec):
    cfg=re.sub(r'\\\*[^\n]*','',open(REPO+'/'+CORPUS[spec]['cfg']).read())
    m=re.search(r'SYMMETRY\s+(\w+)',cfg)
    if not m: return []
    t=_defs_text(spec); d=re.search(rf'^{m.group(1)}\s*==(.*?)(?=^\S|\Z)',t,re.M|re.S).group(1)
    names=re.findall(r'(?:Permutations|ConditionalPerm)\((\w+)\)',d)
    out=[]
    for n in names:
        v=re.search(rf'\b{n}\s*=\s*\{{([^}}]*)\}}',cfg)
        out.append(sorted(x.strip() for x in v.group(1).split(',') if x.strip()))
    return out
def group(sets):
    perms=[[dict(zip(s,p)) for p in itertools.permutations(s)] for s in sets]
    out=[]
    for combo in itertools.product(*perms) if perms else [()]:
        d={}
        for x in combo: d.update(x)
        out.append(d)
    return out
def prune(v,pats):
    if any(len(p)==0 for p in pats): return v
    k=v[0]
    def match(tok,key): return tok=='*' or tok==key
    if k=='rec':
        items=[]
        for f,x in v[1]:
            sub=[p[1:] for p in pats if match(p[0],f)]
            if sub:
                y=prune(x,sub)
                if y is not None: items.append((f,y))
        return ('rec',tuple(items)) if items else None
    if k in('fun','seq'):
        it=v[1] if k=='fun' else tuple((('at',str(i+1)),x) for i,x in enumerate(v[1]))
        items=[]
        for key,x in it:
            kn=key[1] if key[0]=='at' else repr(key)
            sub=[p[1:] for p in pats if match(p[0],kn)]
            if sub:
                y=prune(x,sub)
                if y is not None: items.append((key,y))
        return ('fun',tuple(items)) if items else None
    return None
def project(state,patterns):
    pats=[p.split('.') for p in patterns]
    return prune(('rec',state),pats)
def norm(v,perm):
    k=v[0]
    if k=='at': return 'A'+perm.get(v[1],v[1])
    if k=='set': return 'S{'+','.join(sorted(norm(x,perm) for x in v[1]))+'}'
    if k=='seq': return 'Q<'+','.join(norm(x,perm) for x in v[1])+'>'
    if k=='rec': return 'R['+','.join(f+':'+norm(x,perm) for f,x in v[1])+']'
    if k=='fun': return 'F('+','.join(sorted(norm(a,perm)+'>'+norm(b,perm) for a,b in v[1]))+')'
    raise ValueError(k)
class Canon:
    def __init__(s,spec):
        s.G=group(sym_sets(spec)); s.memo={}
    def key(s,v):
        if v is None: return 'NONE'
        raw=norm(v,{})
        r=s.memo.get(raw)
        if r is None:
            r=min(norm(v,p) for p in s.G) if len(s.G)>1 else raw
            s.memo[raw]=r
        return r
if __name__=='__main__':
    for sp in CORPUS:
        try: print(sp,sym_sets(sp),len(group(sym_sets(sp))))
        except Exception as e: print(sp,'ERR',e)

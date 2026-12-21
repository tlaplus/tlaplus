import json,glob,math,random,collections,sys
from project import sym_sets
TRUE_P={'GENUINE-safety','MODEL-ARTEFACT','GENUINE-liveness'}; FALSE_ALL={'SAFE-RELAX','SAFE-liveness-only','EQUIV'}
def binom_cdf(k,n,p): return sum(math.comb(n,i)*p**i*(1-p)**(n-i) for i in range(k+1))
def cp_upper(k,n,alpha=0.05):
    if n==0: return float('nan')
    if k==n: return 1.0
    lo,hi=k/n,1.0
    for _ in range(100):
        mid=(lo+hi)/2
        if binom_cdf(k,n,mid)>alpha: lo=mid
        else: hi=mid
    return hi
def load():
    M=[]
    for f in sorted(glob.glob('results/*.json')): M+=json.load(open(f))['mutants']
    return M
def is_true(m,strict): return m['label'] in TRUE_P and not (strict and m['label']=='GENUINE-liveness')
def metrics(M,strict):
    fl=[m for m in M if m['new_outcomes']>0]; ff=[m for m in fl if not is_true(m,strict)]
    T=[m for m in M if is_true(m,strict)]; F=[m for m in M if not is_true(m,strict)]
    return dict(n=len(M),flags=len(fl),false_flags=len(ff),fdr=len(ff)/len(fl) if fl else float('nan'),
                fdr_cp95=cp_upper(len(ff),len(fl)),recall=sum(m['new_outcomes']>0 for m in T)/len(T) if T else float('nan'),
                fpr=sum(m['new_outcomes']>0 for m in F)/len(F) if F else float('nan'),n_true=len(T),n_false=len(F))
def behaviours(M):
    G=collections.OrderedDict()
    for m in M: G.setdefault((m['spec'],m['line'],m['e10_new'],m['e10_missing'],m['label']),[]).append(m)
    incons=[k for k,v in G.items() if len({x['new_outcomes']>0 for x in v})>1]
    return [v[0] for v in G.values()],incons
def boot(M,strict,B=10000,seed=20261220):
    by=collections.defaultdict(list)
    for m in M: by[m['spec']].append(m)
    specs=list(by); rnd=random.Random(seed); vals=[]
    for _ in range(B):
        s=[rnd.choice(specs) for _ in specs]; fl=ff=0
        for x in s:
            for m in by[x]:
                if m['new_outcomes']>0:
                    fl+=1; ff+= not is_true(m,strict)
        if fl: vals.append(ff/fl)
    vals.sort(); return vals[int(0.95*len(vals))]
if __name__=='__main__':
    M=load(); V=[m for m in M if m['valid']]
    print('mutants',len(M),'valid',len(V))
    for m in M:
        if not m['valid']: print('  INVALID',m['spec'],m['op'],m['line'],m['outcome'],m['distinct'],m['e10_mut'])
    nos=[m for m in V if not sym_sets(m['spec'])]
    print('secondary check (no-symmetry specs): raw new == E10 new for',sum(m['raw_new_nosym']==m['e10_new'] for m in nos),'of',len(nos))
    Bv,inc=behaviours(V); print('behaviours',len(Bv),'inconsistent groups',len(inc))
    for strict in (False,True):
        print('\n== definition:','strict (liveness gaps = false)' if strict else 'primary')
        for name,S in (('mutant level',V),('behaviour level',Bv)):
            r=metrics(S,strict); print(f"  {name:16} n={r['n']} true={r['n_true']} false={r['n_false']} | flags={r['flags']} false_flags={r['false_flags']} FDR={r['fdr']:.3f} CP95_upper={r['fdr_cp95']:.3f} | recall={r['recall']:.3f} FPR={r['fpr']:.3f}")
        print(f"  spec-cluster bootstrap 95th pct of FDR (mutant level): {boot(V,strict):.3f}")
    print('\nper spec (primary): spec n flags false_flags missed_true')
    by=collections.defaultdict(list)
    for m in V: by[m['spec']].append(m)
    for s,L in sorted(by.items()):
        fl=[m for m in L if m['new_outcomes']>0]
        print(f"  {s:18} {len(L):3} {len(fl):3} {sum(not is_true(m,False) for m in fl):3} {sum(is_true(m,False) and m['new_outcomes']==0 for m in L):3}")
    print('\nfalse flags (primary):')
    for m in V:
        if m['new_outcomes']>0 and not is_true(m,False): print(f"  {m['spec']:16} {m['label']:18} {m['op']:22} L{m['line']:4} new_outcomes={m['new_outcomes']} states={m['states_with_new_outcome']}")
    print('\nmissed true (primary):')
    for m in V:
        if m['new_outcomes']==0 and is_true(m,False): print(f"  {m['spec']:16} {m['label']:18} {m['op']:22} L{m['line']}")

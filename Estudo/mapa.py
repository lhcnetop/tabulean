import sys,json,collections,subprocess,os
sys.dont_write_bytecode=True; sys.path.insert(0,'scripts'); sys.stdout.reconfigure(encoding='utf8')
from bench_perfil import limpa
N=3066766
um={k:8 for k in "with_columns round abs clip ceil dt_truncate dt_ordinal_day dt_second diff cum_max forward_fill rolling_sum_7 rolling_sum_100 rolling_max_7 rolling_max_100 sub_2_cols mod_2_cols floordiv_2_cols mod_const floordiv_const min_horizontal total_days cum_sum_over shift shift_over nunique_over median_over rank rank_over str_len dt_hour".split()}
um.update({k:1/8 for k in "lt_2_cols lt_2_cols_f64 lt_2_cols_ts eq_2_cols_str abs_diff_le str_contains".split()})
um.update(str_upper=12,str_upper_acento=16,str_strip=9,str_replace_all=9,str_head_acento=10,str_lower_acento=16)
lin=dict(filter=501405,filter_is_in=737034,filter_select=505416,filter_select_most=3040607,filter_twice=1375533,filter_with_columns=3040607,filter_text=160030,semi_join=737034)
larg=dict(filter=77,filter_is_in=77,filter_select=40,filter_select_most=40,filter_twice=77,filter_with_columns=85,filter_text=77,semi_join=77,sort=77,sort_text=77,join_left=8,join_text=12,join_2_keys=8,cross_join=77*3+24,concat=154,unpivot=60)
out=[]
for c in ("taxi","h2o","sf1"):
    print(f"\n### {c}\n\n| Consulta | ms | juntar pedaços | % do tempo | de quem | cópia | MB de saída |\n|---|---:|---:|---:|---|---|---:|")
    best={}
    for r in json.load(open(f'res/pj_{c}.json')):
        q=r['consulta']
        if q not in best or r['ms']<best[q]['ms']: best[q]=r
    for q,r in best.items():
        wall=(sum(x[2] for x in r['amostras'])+r['paradas'])/17.5
        d=collections.Counter()
        for f,dono,n in r['amostras']:
            if f.startswith('JUNTA'): d[limpa(dono,1)]+=n
        s=sum(d.values())/wall
        if s<.03: continue
        final = c=="taxi" and (q in um or q in larg) or q.startswith("join_")
        mb = N*um[q]/1e6 if q in um else (lin.get(q,N)*larg[q]/1e6 if q in larg and c=="taxi" else None)
        dono=max(d,key=d.get)[:32]
        print(f"| {q} | {r['ms']:.1f} | {min(s,1)*r['ms']:.1f} | {min(s,1):.0%} | `{dono}` | {'final' if final else 'meio'} | {'' if mb is None else f'{mb:.0f}'} |")

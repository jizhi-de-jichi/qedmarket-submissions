# Qedmarket market review

Live snapshot checked 2026-12-04T19:31:35.515886+00:00. This covers 3,984 deadline markets across 1,992 numbered problems, including 3,964 open or closed-unresolved deadlines. This dated snapshot records evidence for review.

- [Verified live deadlines](verified-live-markets.csv)
- [Verified targets and possible solved leads](possible-solved-live-markets.csv)
- [All live deadlines with an evidence or exclusion mark](marked-live-markets.csv)
- [Full market inventory](all-markets.csv)

| Strongest evidence | Problems | Deadlines |
|---|---:|---:|
| verified local | 135 | 271 |
| exact local checks pending | 2 | 4 |
| formal source candidate | 41 | 77 |
| reported candidate | 54 | 109 |
| literature or formalization gap | 11 | 22 |
| incomplete or mismatch | 184 | 368 |
| no evidence found | 1555 | 3113 |

The upstream Formal Conjectures sweep located 1,561 of 1,593 mapped declarations in the pinned research checkout. The report also joins Left to Solve, Prove2Me, Palomar, Conjectures.io and the local verification index.

Start with the exact locally verified rows. A refutation proves the negation of the target statement. The verifier’s supported resolution path needs a separate check. Upstream files and listings still need exact Lean comparison. The mismatch label tracks differences in theorem statements, assumptions, or proof scope. The no-evidence label means this sweep found no match in the sources it checked.

## Locally verified targets with open deadlines

| Problem | Direction | Deadlines |
|---|---|---:|
| [#123](https://qedmarket.com/problems/123) Erdős Problem 676 | refutation | 2 |
| [#126](https://qedmarket.com/problems/126) Erdős Problem 700 (ii) | proof | 2 |
| [#128](https://qedmarket.com/problems/128) Erdős Problem 727 (variant k_2) | proof | 2 |
| [#132](https://qedmarket.com/problems/132) Conjecture 1.35(c) | proof | 2 |
| [#208](https://qedmarket.com/problems/208) Erdős Problem 338 (variant bounded_by_order) | proof | 2 |
| [#227](https://qedmarket.com/problems/227) Central binomial sum $a(n) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n-k}{k}^2 (-16)^k$ (conjecture3) | proof | 2 |
| [#229](https://qedmarket.com/problems/229) Linear recurrence $a(n) = 5a(n-1) - 8a(n-2)$ with $a(0)=0, a(1)=1$ (conjecture_1) | proof | 2 |
| [#250](https://qedmarket.com/problems/250) Tripling until the seed's digits reappear | proof | 2 |
| [#255](https://qedmarket.com/problems/255) $a(n) = \sum_{k=0}^n \binom{2k}{k}^3$ (conjecture1) | proof | 2 |
| [#312](https://qedmarket.com/problems/312) Erdős Problem 338 (variant basis_after_finite_removal) | proof | 2 |
| [#332](https://qedmarket.com/problems/332) Expansion of $\sum_{n \ge 0} \frac{(3n)!}{n!^3} \frac{x^{2n}}{(1-x)^{3n+1}}$ (conjecture_2) | proof | 2 |
| [#344](https://qedmarket.com/problems/344) Least $m > 0$ coprime to $n$ such that $mn \mid C(m+n)$ | proof | 2 |
| [#464](https://qedmarket.com/problems/464) Fanelli–Moscardelli conjecture on approximate roommates stability | refutation | 2 |
| [#504](https://qedmarket.com/problems/504) Erdős Problem 1199 | proof | 2 |
| [#516](https://qedmarket.com/problems/516) Central binomial sum $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$ (conjecture3) | proof | 2 |
| [#517](https://qedmarket.com/problems/517) Central binomial sum $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$ (conjecture4) | proof | 2 |
| [#518](https://qedmarket.com/problems/518) Difference of digit sums in base 3 and base 2 | proof | 2 |
| [#580](https://qedmarket.com/problems/580) Erdős Problem 881 | refutation | 2 |
| [#588](https://qedmarket.com/problems/588) Linear recurrence $a(n) = 5a(n-1) - 8a(n-2)$ with $a(0)=0, a(1)=1$ (conjecture_2) | proof | 2 |
| [#589](https://qedmarket.com/problems/589) Expansion of $\sum_{n \ge 0} \frac{(3n)!}{n!^3} \frac{x^{2n}}{(1-x)^{3n+1}}$ (conjecture_1) | proof | 2 |
| [#619](https://qedmarket.com/problems/619) Denominators of coefficients in Stirling's expansion for $\log(\Gamma(z))$ | proof | 2 |
| [#652](https://qedmarket.com/problems/652) Erdős Problem 1075 | refutation | 2 |
| [#663](https://qedmarket.com/problems/663) Erdős Problem 536 | proof | 2 |
| [#708](https://qedmarket.com/problems/708) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem12_no_solution_d3) | proof | 2 |
| [#709](https://qedmarket.com/problems/709) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem16_no_solution_d3) | proof | 2 |
| [#734](https://qedmarket.com/problems/734) Erdős Problem 252 (variant k_ge_five) | proof | 2 |
| [#741](https://qedmarket.com/problems/741) Erdős Problem 488 | refutation | 2 |
| [#749](https://qedmarket.com/problems/749) Erdős Problem 81 | proof | 2 |
| [#781](https://qedmarket.com/problems/781) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d6) | proof | 2 |
| [#789](https://qedmarket.com/problems/789) Written on the Wall II - Conjecture 72 | refutation | 2 |
| [#790](https://qedmarket.com/problems/790) Written on the Wall II - Conjecture 84 | proof | 2 |
| [#810](https://qedmarket.com/problems/810) Erdős Problem 111 | proof | 2 |
| [#813](https://qedmarket.com/problems/813) Erdős Problem 12 | proof | 2 |
| [#814](https://qedmarket.com/problems/814) Erdős Problem 1221 (ii) | proof | 2 |
| [#826](https://qedmarket.com/problems/826) Erdős Problem 786 (i) | refutation | 2 |
| [#830](https://qedmarket.com/problems/830) Erdős Problem 944 | proof | 2 |
| [#839](https://qedmarket.com/problems/839) Ben Green's Open Problem 93 | proof | 2 |
| [#856](https://qedmarket.com/problems/856) Tao's Optimization Constant 6a / The Union-Closed Sets Conjecture (c6a_lower_bound_improved) | proof | 2 |
| [#857](https://qedmarket.com/problems/857) VCₙ dimension of convex sets in ℝⁿ, ℝⁿ⁺¹, ℝⁿ⁺² (exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_add_one) | proof | 2 |
| [#860](https://qedmarket.com/problems/860) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d7) | proof | 2 |
| [#896](https://qedmarket.com/problems/896) Erdős Problem 1068 | refutation | 2 |
| [#897](https://qedmarket.com/problems/897) Erdős Problem 1145 | refutation | 2 |
| [#900](https://qedmarket.com/problems/900) Erdős Problem 1221 (i) | proof | 2 |
| [#901](https://qedmarket.com/problems/901) Erdős Problem 1221 (iii) | proof | 2 |
| [#904](https://qedmarket.com/problems/904) Erdős Problem 161 | proof | 2 |
| [#912](https://qedmarket.com/problems/912) Erdős Problem 354 | proof | 2 |
| [#930](https://qedmarket.com/problems/930) Erdős Problem 70 (variant omega_one) | refutation | 2 |
| [#953](https://qedmarket.com/problems/953) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d3) | proof | 2 |
| [#957](https://qedmarket.com/problems/957) Beck–Fiala theorem and conjecture | proof | 2 |
| [#958](https://qedmarket.com/problems/958) Convergence of the Flint Hills and Cookson Hills series | proof | 2 |
| [#986](https://qedmarket.com/problems/986) Erdős Problem 272 (variant szabo_strong) | proof | 2 |
| [#1000](https://qedmarket.com/problems/1000) Erdős Problem 917 (variant three_dvd) | refutation | 2 |
| [#1025](https://qedmarket.com/problems/1025) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d3_real) | proof | 2 |
| [#1026](https://qedmarket.com/problems/1026) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem_no_solution_ge6_ge3_real) | proof | 2 |
| [#1044](https://qedmarket.com/problems/1044) Rudin's conjecture on squares in arithmetic progressions (rudins_conjecture_unique) | refutation | 2 |
| [#1093](https://qedmarket.com/problems/1093) Erdős Problem 70 (variant omega_times_two_four) | proof | 2 |
| [#1098](https://qedmarket.com/problems/1098) Erdős Problem 802 | proof | 2 |
| [#1116](https://qedmarket.com/problems/1116) Central binomial sum $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$ (conjecture5) | proof | 2 |
| [#1118](https://qedmarket.com/problems/1118) Central binomial sum $a(n) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n-k}{k}^2 (-16)^k$ (conjecture2) | proof | 2 |
| [#1132](https://qedmarket.com/problems/1132) VCₙ dimension of convex sets in ℝⁿ, ℝⁿ⁺¹, ℝⁿ⁺² (hasAddVCNDimAtMost_n_two_of_convex_rn_add_one) | proof | 2 |
| [#1136](https://qedmarket.com/problems/1136) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem14_no_solution_d3) | proof | 2 |
| [#1158](https://qedmarket.com/problems/1158) Erdős Problem 1032 (variant five) | proof | 2 |
| [#1163](https://qedmarket.com/problems/1163) Erdős Problem 1101 (ii) | proof | 2 |
| [#1182](https://qedmarket.com/problems/1182) Erdős Problem 624 | refutation | 2 |
| [#1194](https://qedmarket.com/problems/1194) Erdős Problem 872 | refutation | 2 |
| [#1195](https://qedmarket.com/problems/1195) Erdős Problem 876 | refutation | 2 |
| [#1213](https://qedmarket.com/problems/1213) Expansion of $\sum_{n \ge 0} \frac{(3n)!}{n!^3} \frac{x^{2n}}{(1-x)^{3n+1}}$ (conjecture_3) | proof | 2 |
| [#1254](https://qedmarket.com/problems/1254) TxGraffiti Conjecture 3: independent domination versus saturation (regular) | refutation | 2 |
| [#1255](https://qedmarket.com/problems/1255) Erdős Problem 1057 | proof | 2 |
| [#1261](https://qedmarket.com/problems/1261) Erdős Problem 1132 (i) | proof | 2 |
| [#1271](https://qedmarket.com/problems/1271) Erdős Problem 338 (variant same_order_after_finite_removal) | proof | 2 |
| [#1277](https://qedmarket.com/problems/1277) Erdős Problem 597 | refutation | 2 |
| [#1281](https://qedmarket.com/problems/1281) Erdős Problem 675 (ii) | proof | 2 |
| [#1285](https://qedmarket.com/problems/1285) Erdős Problem 820 (variant two_pow_upper) | proof | 2 |
| [#1294](https://qedmarket.com/problems/1294) Ben Green's Open Problem 88 | proof | 2 |
| [#1312](https://qedmarket.com/problems/1312) Open Quantum Problem 23: SIC-POVMs (sicPOVMs) | proof | 2 |
| [#1314](https://qedmarket.com/problems/1314) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d5) | proof | 2 |
| [#1315](https://qedmarket.com/problems/1315) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem_no_solution_ge6_ge3) | proof | 2 |
| [#1361](https://qedmarket.com/problems/1361) Erdős Problem 18 (erdos_18a) | proof | 2 |
| [#1362](https://qedmarket.com/problems/1362) Erdős Problem 18 (erdos_18b) | proof | 2 |
| [#1363](https://qedmarket.com/problems/1363) Erdős Problem 18 (erdos_18c) | proof | 2 |
| [#1375](https://qedmarket.com/problems/1375) Erdős Problem 566 | refutation | 2 |
| [#1386](https://qedmarket.com/problems/1386) Erdős Problem 790 (variant near_linear) | proof | 2 |
| [#1397](https://qedmarket.com/problems/1397) Ben Green's Open Problem 41 (variant double_exponential_bound) | proof | 2 |
| [#1410](https://qedmarket.com/problems/1410) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_56) | proof | 2 |
| [#1411](https://qedmarket.com/problems/1411) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_58) | proof | 2 |
| [#1412](https://qedmarket.com/problems/1412) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_64) | proof | 2 |
| [#1413](https://qedmarket.com/problems/1413) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_69) | proof | 2 |
| [#1414](https://qedmarket.com/problems/1414) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_70) | proof | 2 |
| [#1415](https://qedmarket.com/problems/1415) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_72) | proof | 2 |
| [#1416](https://qedmarket.com/problems/1416) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_75) | proof | 2 |
| [#1417](https://qedmarket.com/problems/1417) The Gerstenhaber problem for three commuting matrices | proof | 2 |
| [#1419](https://qedmarket.com/problems/1419) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem8_no_solution_d3_real) | proof | 2 |
| [#1454](https://qedmarket.com/problems/1454) Erdős Problem 1066 (variant higher_dim) | refutation | 2 |
| [#1464](https://qedmarket.com/problems/1464) Erdős Problem 326 | proof | 2 |
| [#1490](https://qedmarket.com/problems/1490) Green's Open Problem 15 | proof | 2 |
| [#1520](https://qedmarket.com/problems/1520) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem10_no_solution_d4) | proof | 2 |
| [#1558](https://qedmarket.com/problems/1558) Erdős Problem 1183 | proof | 2 |
| [#1562](https://qedmarket.com/problems/1562) Erdős Problem 156 | proof | 2 |
| [#1568](https://qedmarket.com/problems/1568) Erdős Problem 252 | proof | 2 |
| [#1579](https://qedmarket.com/problems/1579) Erdős Problem 573 | refutation | 2 |
| [#1589](https://qedmarket.com/problems/1589) Erdős Problem 852 (i) | proof | 2 |
| [#1601](https://qedmarket.com/problems/1601) Ben Green's Open Problem 84 (variant ultraflat_mod) | proof | 2 |
| [#1610](https://qedmarket.com/problems/1610) Tug of war score between prime gap increases and decreases (conjecture1) | proof | 2 |
| [#1611](https://qedmarket.com/problems/1611) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_59) | proof | 2 |
| [#1612](https://qedmarket.com/problems/1612) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_60) | proof | 2 |
| [#1613](https://qedmarket.com/problems/1613) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_68) | proof | 2 |
| [#1624](https://qedmarket.com/problems/1624) Refactorable Numbers (zelinsky_refactorable_progression_conjecture) | proof | 2 |
| [#1674](https://qedmarket.com/problems/1674) Erdős Problem 75 | proof | 2 |
| [#1700](https://qedmarket.com/problems/1700) Floor of $n^2$ divided by the sum of products of consecutive divisors of $n$ | proof | 2 |
| [#1701](https://qedmarket.com/problems/1701) Open Quantum Problem 23: SIC-POVMs (hasSICPOVM_71) | proof | 2 |
| [#1703](https://qedmarket.com/problems/1703) Monochromatic quantum graphs (inherited vertex colorings) (eqSystem8_no_solution_d3) | proof | 2 |
| [#1714](https://qedmarket.com/problems/1714) Invariant Subspace Problem | refutation | 2 |
| [#1767](https://qedmarket.com/problems/1767) Erdős Problem 1088 | proof | 2 |
| [#1774](https://qedmarket.com/problems/1774) Erdős Problem 173 | proof | 2 |
| [#1775](https://qedmarket.com/problems/1775) Erdős Problem 174 (variant graham) | refutation | 2 |
| [#1786](https://qedmarket.com/problems/1786) Erdős Problem 653 | proof | 2 |
| [#1787](https://qedmarket.com/problems/1787) Erdős Problem 654 | proof | 2 |
| [#1788](https://qedmarket.com/problems/1788) Erdős Problem 654 (variant general_position) | proof | 2 |
| [#1801](https://qedmarket.com/problems/1801) Erdős Problem 790 | refutation | 2 |
| [#1812](https://qedmarket.com/problems/1812) Ben Green's Open Problem 55 | proof | 2 |
| [#1816](https://qedmarket.com/problems/1816) Mathoverflow 235893 | refutation | 2 |
| [#1838](https://qedmarket.com/problems/1838) QED-E108: KdV with a cosine coefficient | refutation | 2 |
| [#1858](https://qedmarket.com/problems/1858) Erdős Problem 1132 (ii) | proof | 2 |
| [#1862](https://qedmarket.com/problems/1862) Erdős Problem 352 | proof | 2 |
| [#1866](https://qedmarket.com/problems/1866) Erdős Problem 995 | refutation | 3 |
| [#1867](https://qedmarket.com/problems/1867) Erdős Problem 996 | refutation | 2 |
| [#1869](https://qedmarket.com/problems/1869) Green's Open Problem 85 | refutation | 2 |
| [#1883](https://qedmarket.com/problems/1883) Lennon–Pittel conjecture on random stable matchings | proof | 2 |
| [#1898](https://qedmarket.com/problems/1898) Some conjectures about ranks of elliptic curves over ℚ (exists_rank_ge_thirtytwo) | proof | 2 |
| [#1904](https://qedmarket.com/problems/1904) Kakeya problem | proof | 3 |
| [#1975](https://qedmarket.com/problems/1975) Fuglede's conjecture in dimensions 1 and 2 (variant dim_2) | refutation | 2 |
| [#2027](https://qedmarket.com/problems/2027) The Balister–Győri–Schelp conjecture | proof | 2 |
| [#2085](https://qedmarket.com/problems/2085) Hadwiger–Nelson: the plane needs at least 4 colours | proof | 2 |
| [#2089](https://qedmarket.com/problems/2089) 2^n is not an irrationality sequence (Kovač–Tao 2024), formalized | proof | 1 |

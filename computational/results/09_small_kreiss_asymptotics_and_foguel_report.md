# Circular variation in LMV Theorem 1.6 and upper-triangular block operators: numerical companion

- three-point values at the Lean point (B=2..6): B=2: 3.0048, B=3: 3.0038, B=4: 3.0036, B=5: 3.0036, B=6: 3.0036
- numerical sup of the circular variation: B=2: 3.1927 (C = 15.96), B=3: 3.1918 (C = 15.96), B=4: 3.1926 (C = 15.96)
- Lean lower bound: sup V >= 5/2 for every B >= 2, so C = 5 sup V >= 12.5 on this route; a constant below 2.2 for sup V (C = 11) is impossible.
- block operators: beta=0.3333: max offDiag 7.330, growth exponent 0.599, beta=0.5000: max offDiag 3.418, growth exponent 0.453, beta=1.0000: max offDiag 1.091, growth exponent -0.036

Status: Question 1 is answered by LMV Theorem 1.6 (strong Kreiss form, alpha(K) = (K-1)/(K-1+C)); Questions 2 and 4 remain OPEN. The Q2 block is a numerical probe only.

## Checks
- [x] GRID phase locking zeta_j^N = -(-1)^j (exact integers, B=2..4, n=1..3) 
- [x] GRID all-pi grid has no alternating pair 
- [x] CERT three-point value >= 5/2 at the Lean point z (B=2..6) min=3.003590
- [x] VAR numerical sup V >= 5/2 (consistent with Lean lower bound) min sup=3.1918
- [x] VAR numerical sup V <= 10 (consistent with the paper's upper bound) max sup=3.1927
- [x] VAR constant below 2.2 is not attained (sup V > 2.2 for all B) 
- [x] VAR sup V does not decrease to 2 as B grows (spread < 0.2) spread=0.0010
- [x] Q2 NUMERICAL tuned matrices respect Kreiss-Spijker  max ||T^n|| <= e K N 
- [x] FOG exact power formula (offDiag_k = sum_j S*^(k-1-j) G S^j), k <= 120 
- [x] FOG Hankel collapse offDiag_k = k S*^(k-1) G 
- [x] FOG ||offDiag_k|| <= ||T^k|| (all k, beta) 
- [x] FOG sandwich max_k ||offDiag_k|| <= cond(S_Lyap), ||S T S^-1|| <= 1 

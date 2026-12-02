# Simultaneous Multi-Frey Rigidity, Local Dihedral Irreducibility, and Unconditional $638$-Digit Divisibility for $x^7 + y^7 = z^n$

**Author:** Brian Daley (Egra, `brian@egra.ai`)  
**Date:** December 2026  
**MSC 2020:** Primary `11D41`, `11F41`; Secondary `11F80`, `11G05`, `68V20`

## Overview

This repository accompanies the preprint [`paper/main.pdf`](paper/main.pdf) and provides a complete, self-contained verification package proving unconditionally—with **zero** Big Image Conjecture, **zero** $X_0(4p)(K_7)$ isogeny bounds, **zero** floating-point arithmetic, and **zero** lower bound on the exponent $n \ge 2$—the following two theorems for the open generalized Fermat equation $x^7 + y^7 = z^n$:

> **Theorem 1.1 (Simultaneous Multi-Frey Rigidity):** For every prime $p \ge 5$ ($p \neq 7$) and every nontrivial primitive integer solution $(a, b, c)$ to $x^7 + y^7 = z^p$, both unit-coefficient untwisted Freitas elliptic curves $E^{(1),*}_{a,b}$ and $E^{(2),*}_{a,b}$ over $K_7 = \mathbb{Q}(\zeta_7)^+$ are locally absolutely irreducible at $\mathfrak{q}_2 = (2)$ (tame inertia $C_3$ / projective decomposition image $S_3$, and wild inertia $\mathrm{SL}_2(\mathbb{F}_3)$, respectively), all five newforms of $S_2^{\mathrm{new}}(\mathfrak{q}_2^3)$ and the unique newform of $S_2^{\mathrm{new}}(\mathfrak{q}_2^2)$ are realized by Frey curves attached to the trivial solutions $(0, 1)$ and $(1, -1)$, their Galois conjugates, and the $(-1)$-quadratic twist of $E^{(1),*}_{1,1}$ (where $(1, 1)$ solves $x^7 + y^7 = 2z^n$), and there exists $\sigma \in \mathrm{Gal}(K_7/\mathbb{Q})$ such that simultaneously
> $$\bar{\rho}_{E^{(1),*}_{a,b}, p} \simeq \bar{\rho}_{\mathrm{BC}(196b1), p} \qquad \text{and} \qquad \bar{\rho}_{E^{(2),*}_{a,b}, p} \simeq \bar{\rho}_{\sigma(E^{(2),*}_{0,1}), p}.$$

> **Theorem 1.2 (Unconditional All-Exponents $638$-Digit Divisibility & Explicit Height Bounds):** For **every** integer $n \ge 2$, every nontrivial primitive integer solution $(a, b, c)$ to $x^7 + y^7 = z^n$ satisfies $7 \nmid (a + b)$ and:
> - $12 \mid ab$ and $43 \mid ab$ (finite-field trace steps kernel-verified in Lean 4.35.0; multi-Frey elimination direct without Dahmen–Siksek for $n = 5$, building on BCDF 2025 Thm. 1.4(1) and `beal-x7y7zn-4divab-2026`), and $60 \mid ab$ (finite-field trace steps kernel-verified in Lean 4.35.0, using Dahmen–Siksek for $n = 5$);
> - $M_{13} > 7.302 \times 10^{29} \mid ab$ ($E^{(2),*}$ alone, $13$ odd primes, using Dahmen–Siksek for $n = 5$ on $10$ of the $13$ primes: $71, 127, 139, 211, 307, 587, 631, 643, 839, 1051$, of which $127, 211, 643$ lose their $n = 5$ dependence once paired with $E^{(1),*}$) and $M_{18} > 5.260 \times 10^{41} \mid ab$ (without Dahmen–Siksek in our elimination, $18$ odd primes);
> - $M_{189} = 4 \prod_{q \in \mathcal{S}_{189}} q > 7.3452 \times 10^{637} \mid ab$ ($189$ certified odd primes $\le 21{,}841$, discovered by an exhaustive scan up to $50{,}000$, $638$ digits, eliminating all but $6.25 \times 10^{-582}$ of primitive pairs $(a, b)$);
> - $\max(|a|, |b|) > 8.5704 \times 10^{318}$ ($319$ digits) and $|c|^n = |a^7 + b^7| \ge 7 M_{189}^3 > 2.7740 \times 10^{1914}$ ($1{,}915$ digits).

> **Open-problem status:** Full unconditional resolution of $x^7 + y^7 = z^n$ ($n \ge 2$) in the remaining regime $4 \mid ab$, $7 \nmid (a + b)$ remains **open** (all prime exponents $p \ge 11$ remain open unconditionally; $p = 11$ is resolved conditionally under GRH by Dahmen–Siksek 2014, and all $p \ge 13$ remain open even under GRH). Section 3 documents the exact dyadic twist barrier ($0/448$ conductor differences mod $8$ between $4 \parallel ab$ and $(0, 1)$).

---

## Verification Layers & Exact Trust Boundary

| Layer | Files | Verified Scope |
|---|---|---|
| **Lean 4.35.0** | `lean/BealX7Y7ZnMultiFrey.lean`, `lean/verify_lean.sh`, `lean/lean_verify.log` | `14` standalone zero-dependency theorems (`-DwarningAsError=true`, `0` warnings, standard core axioms `propext`, `Classical.choice`, `Quot.sound` only): $\mathcal{O}_{K_7}$ arithmetic, both unit syzygies ($E^{(1),*}, E^{(2),*}$), explicit unit inverses, $d_7(t^2+2t-1)^2 = -7$, $\Phi_7 = g_1 g_2 g_3$; universal Tate Step 5 for $E^{(1),*}_{4u,2v+1}$ ($4 \parallel b_6'$, Kodaira $\mathrm{IV}$) and Step 4 for $E^{(2),*}_{4u,2v+1}$ ($2 \parallel a_4'$, Kodaira $\mathrm{III}$); universal $2 \times 2$ integral-domain dihedral local irreducibility & fixed-space vanishing; $|\mathrm{SL}_2(\mathbb{F}_3)| = 24$ with no index-$2$ subgroup & inertia forcing ($|\Phi|=24$ and $|\Phi|=3$); prime level-lowering conditions; $\mathbb{F}_7, \mathbb{F}_{27}, \mathbb{F}_{125}, \mathbb{F}_{43}$ trace proofs ($12 \mid ab$, $60 \mid ab$, $43 \mid ab$); algebraic sum-of-squares proof of $|ab| \ge M$, $\max(|a|,|b|)^2 \ge M$, and $|a^7+b^7| \ge 7 M^3$. |
| **Exact Integer Python** | `scripts/k7_level_q2cubed_engine.py`, `scripts/run_tamper_tests.py`, `certificates/k7_level_q2cubed_exact_cert.json`, `certificates/engine_verify.log` | **Pure Python 3 stdlib, zero third-party packages (`0` `numpy`/`scipy`/`math` imports), zero float literals, zero `assert` (`PYTHONOPTIMIZE=1` immune), deterministic JSON output:** pure-integer Hurwitz quaternion construction of $48 \times 48$ matrices $S_N, W_{\mathfrak{q}_2}$, and $8$ Hecke operators; exact symmetry, pairwise commutation, BOTH exact integer annihilators $(T_{\mathfrak{p}_3}-8I)T_{\mathfrak{p}_7}(T_{\mathfrak{p}_7}-4I)(64I-S_N) = 0$ and $(T_{\mathfrak{p}_3}-4I)(T_{\mathfrak{p}_7}+4I)(T_{\mathfrak{p}_7}-4I)(64I-S_N) = 0$ in $M_{48}(\mathbb{Z})$, exact rational (`Fraction`) eigenspace decomposition; AST audit + `6` live negative-control tamper tests (`4` Python + `2` mandatory live PARI/GP controls, or `--skip-gp` for Python-only subset). |
| **PARI/GP** | `scripts/verify_multifrey_certificates.gp`, `certificates/k7_level_q2cubed_matrices.gp`, `certificates/certified_primes_189.json`, `certificates/gp_verify.log` | Independent `8`-part exact verification: $K_7$ ($h^+ = 1$); both unit syzygies; `128/128` mod-$32$ Kodaira $\mathrm{IV}$/$\mathrm{III}$, `32/32` mod-$16$ $\mathrm{SL}_2(\mathbb{F}_3)$ resolvents, $M_{4u,v} \equiv M_{0,1} \pmod 4$; geometric identification of all `5` level-$\mathfrak{q}_2^3$ forms + $\mathrm{BC}(196b1)$; Shimizu dimensions, exact $\mathbb{Z}[Z]$ `charpoly`, and both master annihilators; `42/42` $\mathfrak{p}_7$, `8/8` $\mathfrak{p}_3$, `24/24` $\mathfrak{p}_5$, $r \leftrightarrow r^{-1}$ symmetry at $q=43$, and all `187/187` split primes ($M_{189}$ `638` digits, height bounds `319` / `1,915` digits); `GP_TAMPER_MODE=1` and `GP_TAMPER_SPLIT=1` negative controls. |
| **Cited Literature** | See `paper/main.tex` bibliography | Tate (1975), Ogg (1967), Serre–Tate (1968), Kraus (1990), Serre (1972, 1979), Raynaud (1974), Silverman (1994), Derickx–Najman–Siksek (2020), Freitas–Siksek (2015, Thm 7), Carayol (1986, 1989), Jacquet–Langlands (1970), Bushnell–Henniart (2006), Shimizu (1963, 1965), Voight (2021), Darmon–Merel (1997), Dahmen–Siksek (2014), Lamé (1839), Billerey–Chen–Dieulefait–Freitas (*Math. Comp.* 2025), and `brian-egra/beal-x7y7zn-4divab-2026` (`a4999d0`). Not re-proved in Lean. |

---

## Repository Structure

```text
.
├── LICENSE
├── README.md
├── SHA256SUMS.txt
├── certificates/
│   ├── certified_primes_189.json
│   ├── engine_verify.log
│   ├── gp_verify.log
│   ├── k7_level_q2cubed_exact_cert.json
│   └── k7_level_q2cubed_matrices.gp
├── lean/
│   ├── BealX7Y7ZnMultiFrey.lean
│   ├── lakefile.lean
│   ├── lean-toolchain
│   ├── lean_verify.log
│   └── verify_lean.sh
├── paper/
│   ├── main.pdf
│   └── main.tex
└── scripts/
    ├── k7_level_q2cubed_engine.py
    ├── run_tamper_tests.py
    └── verify_multifrey_certificates.gp
```

---

## Quickstart Verification

### 1. Verify All 14 Standalone Lean 4.35.0 Theorems (`-DwarningAsError=true`)

```bash
./lean/verify_lean.sh
```

### 2. Recompute Exact Integer $48 \times 48$ Matrices, Full `189`-Prime PARI/GP Certificate & `6/6` Tamper Suite

```bash
PYTHONOPTIMIZE=1 python3 -O scripts/k7_level_q2cubed_engine.py
(cd scripts && gp -q -s 128M verify_multifrey_certificates.gp)
PYTHONOPTIMIZE=1 python3 -O scripts/run_tamper_tests.py
```

### 3. Verify SHA-256 Checksums (Preserved Byte-Identically After Quickstart!)

```bash
shasum -a 256 -c SHA256SUMS.txt
```

### 4. Rebuild the Preprint PDF

```bash
cd paper
pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
```

## License

MIT License. See [`LICENSE`](LICENSE).

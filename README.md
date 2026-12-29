# Upper Bound on the 3D Congruent Packing Density of the Regular Tetrahedron ($C_{102a}$)

Lean 4.36.0 + Mathlib v4.36.0 formalization proving

$$C_{102a} \le \frac{24999999999999}{25000000000000} = 1 - 4 \times 10^{-14}$$

for the supremum upper packing density of congruent copies of the regular tetrahedron
$K_{\mathrm{tet}} = \{x \in \mathbb{R}^3 : -x_1 - x_2 - x_3 \le 1,\; -x_1 + x_2 + x_3 \le 1,\; x_1 - x_2 + x_3 \le 1,\; x_1 + x_2 - x_3 \le 1\}$
in $\mathbb{R}^3$ under arbitrary rigid motions (`teorth/optimizationproblems` constant `102a`).

This improves upon the published unstarred bound $1 - 2.6 \times 10^{-25}$ of `[GEK2011]` (empty-space fraction $4 \times 10^{-14}$ is more than $1.5 \times 10^{11}$ times $2.6 \times 10^{-25}$) using an elementary four-radius constant-chord edge-defect proof; recent unrefereed starred computer-assisted bounds (`[Xia2026]`, `[Hou2026-102a]`, and `[BG2026-102aQ]`, down to $1 - 3.0086 \times 10^{-5}$*) are numerically sharper.

## Method

An elementary four-radius constant-chord edge-defect proof using the tetrahedron's acute dihedral angle $\theta_{\mathrm{tet}} = \arccos(1/3) \approx 70.529^\circ$:

- **Parameters & trigonometric bounds (`Tetrahedron/Defs.lean`, `Tetrahedron/TrigBounds.lean`)**: Fixes $R_t = 91/100$, $R_v = 1/20$, $t_{\mathrm{trim}} = 1/10$, $r = 2/85$, $\kappa = 17/8$, four radii $s_0 = 3/125000$, $s_1 = 43/500000$, $s_4 = 149/50000$, $s_5 = 1191/2000$ (slope parameters $g_{\mathrm{lim},1} = 42/100$, $g_{\mathrm{lim},4} = 66/100$, $g_{\mathrm{lim},5} = 6/100$), and proves explicit rational enclosures for $\pi$, $\sqrt{2}$, $\sqrt{3}$, $\theta_{\mathrm{tet}}$, $\alpha_{\mathrm{tet}} = \theta_{\mathrm{tet}}/(2\pi)$, $c_1 = \sin(\theta_{\mathrm{tet}}/2)/2$, acute wedge linear slopes $c_{\mathrm{up}}(g_{\mathrm{lim}})$, and $f_{\mathrm{cc}}(t) = (\arccos t - t\sqrt{1-t^2})/\pi$.
- **Spherical measure & acute dihedral wedge bounds (`Tetrahedron/SphereMeasure.lean`, `Tetrahedron/WedgeBound.lean`)**: Defines the normalized spherical measure $\sigma$ on $S^2$ and constant-chord kernel $w_{\mathrm{cc}}(c, \rho; x)$, proves half-space, radial-shell, and acute shifted dihedral wedge bounds, and reduces to a single spherical cap once the point is at distance $\ge \rho / \sin \theta_{\mathrm{tet}} = \frac{3}{2\sqrt{2}}\rho$ from the edge line.
- **Tetrahedron geometry & vertex bound (`Tetrahedron/Geom.lean`, `Tetrahedron/VertexBound.lean`)**: Proves $\operatorname{vol}(K_{\mathrm{tet}}) = 8/3$, $T_d$ symmetry transitivity, trimmed-edge separation $\ge t_{\mathrm{trim}}$, non-incident face clearance, the ball classification inside $B(p, r)$ (zero, one, or two faces), and the vertex neighbor bound $M_v \le 24$ via Girard's 3-halfspace inclusion-exclusion and an acute vertex slice bound.
- **Two-cap, chord-cap sum & global density (`Tetrahedron/Closure.lean`, `Tetrahedron/GlobalDensity.lean`)**: Proves the 3D two-cap lemma and a chord-cap sum inequality for any number $k \ge 1$ of disjoint caps, followed by a case analysis on the number of neighbouring bodies across $\rho_i = s_i r$, point multiplicities $M_{\mathrm{pt}}(s_0, s_1, s_4, s_5) \le (5, 5, 5, 41)$, and Tonelli–Fubini aggregation yielding $C_{102a} \le 1/(1 + b_{\mathrm{cert}}) \le 24999999999999/25000000000000$.
- `Challenge.lean` isolates the theorem statement with zero local imports and one Comparator placeholder `sorry`; `Solution.lean` proves `TetrahedronPacking.upper_bound` with zero `sorry`.

## Build

```bash
cd upper-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

## License

MIT. Copyright (c) 2026 G. Du.

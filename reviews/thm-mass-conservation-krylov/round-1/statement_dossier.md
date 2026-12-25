# Statement dossier for mass_conservation_krylov

## Independent reading of the formal statements (L1)

I translated the definitions and declaration types before reading the pack's natural-language claims, source summary or proof scripts. The assignment identified areas to scrutinize. The proofs already existed, so this is a retrospective review. The trusted definitions are in [the Spec](../../../domains/mass_conservation_krylov/FloodLeanMassConservationKrylov/Spec/MassConservationKrylov.lean). Read the numbered entries against [Challenge](../../../domains/mass_conservation_krylov/Challenge/MassConservationKrylov.lean) in file order.

### Notation and quantifiers

Use real arithmetic. Write N for the cardinality of the cell type C. Cell and face sums are finite. A face f has two endpoints l and r, which may agree. Write B_fi = [l(f)=i] − [r(f)=i]. The incident set contains f when either endpoint equals i. Write q_i for its sum of B_fi Q_f. There is one shared Q_f per face. Put ΔV_i = V_i(new_i) − V_i(old_i), h = dt, b = boundary, S = source, R_i = ΔV_i + h(q_i + b_i − S_i) and D = ΣΔV_i + h(Σb_i − ΣS_i). The norm is √(ΣR_i²). No sign, monotonicity, or time-step assumption is implicit.

### Balance

1. **fv_internal_flux_telescoping**. For every mesh and every Q, Σ_i q_i = 0. A loop contributes zero even though its face occurs once in the incident set.
2. **fv_subdomain_flux_balance**. For any finite U of cells, Σ over U of q_i equals Σ_f ([l(f)∈U] − [r(f)∈U]) Q_f. Here C itself need not be finite.
3. **discrete_global_mass_conservation_bound**. If ‖R‖₂ ≤ ε then |D| ≤ √N ε. Under that hypothesis the theorem also gives D = 0 if every R_i vanishes. The converse fails for opposite residuals.
4. **cellwise_tolerance_mass_bound**. Given any W and |R_i| ≤ τ a_i for i in W, |D| ≤ τ Σ_{i∈W} a_i + Σ_{i∉W} |R_i|. Only the products on W have forced nonnegative sign. W may be empty. Untested cells need separate accounting.
5. **multi_step_mass_drift_bound**. One mesh, a common V, a state sequence η and steps indexed by all naturals are given. Each step n uses η_n and η_{n+1} as endpoints and has ‖R_n‖₂ ≤ the same ε. For every natural K, the absolute value of Σ_i (V_i(η_Ki) − V_i(η_0i)) + Σ_{n<K} h_n (Σb_n − ΣS_n) is at most K√N ε. This includes K = 0. Acceptance is assumed for all n.
6. **linearized_step_mass_conservation_bound**. Hold old state, V, h, source, and all coefficients fixed. Use Q_f(η) = q0_f + t_f(η_l − η_r), b_i(η) = g_i + p_i η_i and A = diag(d+hp) + h Bᵀ diag(t) B. Assume ‖Aδ + R(η)‖₂ ≤ εLin. Then
   - |Σ_i (d_i + hp_i)δ_i + Σ_i R_i(η)| ≤ √N εLin.
   - R_i(η+δ) = (Aδ)_i + R_i(η) + e_i for each i, where e_i = V_i(η_i+δ_i) − V_i(η_i) − d_i δ_i.
   - |D(η+δ)| ≤ √N εLin + Σ_i |e_i|.
   - If each e_i = 0, the bound reduces to √N εLin. No derivative, small remainder, SPD, or convergence premise occurs.

### Matrix and subspace

For 7–9 let A = diag(d) + α Bᵀ diag(t) B with α > 0, every d_i > 0 and t_f ≥ 0. For any operator T and vector u, K_m(T,u) spans T^k u for 0 ≤ k < m. Write E(v) = vᵀAv. Hilbert structure means there exists a real inner-product core with inner product xᵀAy and complete induced uniform space.

7. **casulli_stelling_linearization_spd_hilbert**. If C is nonempty, A is symmetric, min d > 0, E(v) ≥ (min d) Σv_i² for every v, E(v) > 0 for nonzero v, A is positive definite and induces the stated Hilbert structure.
8. **casulli_stelling_krylov_subspace_valid**. For any r and every natural m, K_m(A,r) has dimension at most m, lies in K_{m+1}, and maps under A into K_{m+1}. Ax = r has a unique solution x in the full space and x belongs to K_N. For each m exactly one y in K_m minimizes E(y−x) there. This includes m = 0 and r = 0.
9. **casulli_stelling_preconditioned_krylov_valid**. Given any one invertible real matrix P and r, some solution x of Ax = r belongs to K_N(PA,Pr). Each K_m(PA,Pr) has a unique minimizer of E(y−x) using A. No symmetry of P or PA is required. Neither an iteration producing these minimizers nor a varying P is represented.
10. **casulli_stelling_anchored_spd**. Keep α > 0 and t ≥ 0, allow d ≥ 0, and require each cell to reach a cell of positive d along zero or more edges of positive t in either direction. A is positive definite and induces the Hilbert structure. There is no quantitative lower constant in this conclusion.
11. **zero_storage_not_posDef**. With C nonempty and all d_i = 0, A fails positive definiteness for any real α and t. The constant vector suffices. This says nothing about just one vanishing entry.

### Perturbed volumes

Write Ṽ_i(x) = (1 + δ_i)V_i(x). Here δ is a cell multiplier error, unrelated to the update in 6.

12. **subgrid_table_quantization_error_bound**. At a given η let v_i = V_i(η_i) ≥ 0. Assume |δ_i| ≤ b for every i, b < 1. The total change ΣṼ_i(η_i) − Σv_i equals Σδ_i v_i, with magnitude ≤ b Σv_i. If δ_i = b wherever v_i > 0 then the signed upper bound is attained, strictly positive if b > 0 and some v_i > 0. If all curves have the form A_i(x−z_i) for all x with A_i > 0, then for each cell and any η′ with Ṽ_i(η′) = v_i, |η′−η_i| = |δ_i| (η_i−z_i)/(1+δ_i).
13. **one_percent_table_shift_at_ten_feet**. For a > 0 and arbitrary z, if (1+1/100)a(η′−z) = a((z+10)−z), then |η′−(z+10)| = 10/101, strictly between 9.9 × 0.01 and 0.1. Units and any permissible error policy are external.
14. **table_stage_shift_lower_bound**. Suppose a > 0, |V(x)−V(y)| ≤ a|x−y| for all real x,y, V(η) ≥ 0, δ > −1 and (1+δ)V(η′) = V(η). Then |η′−η| ≥ |δ| V(η)/((1+δ)a). Neither existence nor uniqueness of η′ follows from this conditional inequality.
15. **quantized_table_step_mass_bound**. Replace only the volume field of a step by Ṽ. Assuming ‖R̃‖₂ ≤ ε, |D̃| ≤ √N ε and |D| ≤ √N ε + Σ_i |δ_i| |ΔV_i| on the very same states and flux data. No restriction on the δ_i or volume signs occurs here. One multiplier per cell applies at both endpoints. There is no comparison of separately solved trajectories.

### Witnesses and controls

The following are the eight existential [witness types](../../../domains/mass_conservation_krylov/FloodLeanMassConservationKrylov/Witness/MassConservationKrylov.lean), followed by two further existential controls. Cell examples use two cells and one face unless scalar.

- **casulliStellingValid_witness** gives admissible α, d, t with strictly positive sole face weight.
- **anchoredStorageValid_witness** supplies an anchored mesh and admissible data with d₁ = 0.
- **acceptedL2_witness** gives an accepted step for some ε with nonzero face flux and a change of state.
- **acceptedCellwise_witness** gives an accepted step with all cells tested and τ > 0. Strictly positive residual is not required.
- **acceptedRun_witness** gives an accepted infinite run, with the first cell increasing over its first step.
- **inexactLinearSolve_witness** gives some r, nonzero correction and tolerance for the 0→1 mesh with α, d and t all one. The type leaves r free.
- **quantizedTableValid_witness** supplies admissible data with positive error cap and positive volume in cell zero. The cap alone need not be attained.
- **stageShiftValid_witness** realizes the scalar hypotheses with distinct stages.
- **untested_cell_defect_control** realizes zero tolerance and unit weights on {0} with D = 1. This refutes dropping the complement without further assumptions.
- **mixed_sign_quantization_cancels_control** realizes two positive volumes and two nonzero admissible errors with zero total perturbation. Opposite signs follow from the weighted sum.

The additional helper **twoCellStep_residual** states that each residual vanishes for the 0→1 mesh, identity volume, h = 1, old (2,0), new (1,1), Q = 1 and zero boundary and source.

### First unjustified step and non-claims

The first step requiring outside evidence is identifying any program's accepted state, residual scaling, shared face data and omitted branches with the formal inputs. A small linear residual alone never supplies the hypotheses about the updated volume error. No floating-point implementation, guard or limiter, nonlinear solve, CG recurrence, flexible preconditioner, physical validation or regulatory conclusion follows.

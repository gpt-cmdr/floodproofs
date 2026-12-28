# Wave stability, tilted surface balance and dry crest discharge

A stable step can become unstable when the update rule changes. For a two-cell
difference mode, two explicit steps followed by one implicit step amplify a
particular initial history. The example persists even if each update is scaled
down by one percent. This is a test of what individual spectral checks can
guarantee under unrestricted switching.

The five **L1** statements below concern exact arithmetic. The trusted statement
surface is [Models.lean](FloodLeanTiltedWeir/Spec/Models.lean). Its abstraction
ledger describes what a future engine comparison would need to exercise.
[Examples.lean](FloodLeanTiltedWeir/Witness/Examples.lean) supplies concrete inputs.

## Reading the statements

### 1. Small imaginary modes

`rkl2_imaginary_axis_instability` treats every natural stage count s ≥ 2.
Let N = s(s+1). The definition uses the full three-term Legendre recurrence and
the affine argument 1 + 4z/(N−2). The coefficient multiplying the
Legendre polynomial is (N−2)/(2N). No power series or remainder
estimate is a hypothesis.

The squared modulus at iy is 1 + y⁴(c₄ + y² r(y)) for continuous r.
The strict bound c₄ > 1/18 excludes a positive interval of stability
around zero on either side of the imaginary axis origin. The neighborhood can depend on s.
No conclusion about all frequencies or damped modes follows.

### 2. Scalar loss of positivity

`ros2_stiff_negative_overshoot` uses γ = 1−1/√2. For z ≤ 0 the unique global
minimum is −(√2−1)/2 at z = −(3√2+4). A positive input to this scalar
decay step can change sign. The result does not estimate mass errors at
a storage kink.

### 3. Individually stable steps and a growing product

`unrestricted_switching_resonance` uses d = 6/5 and row stiffness d/2 = 3/5.
The explicit matrix E has determinant one. Its two distinct roots have
modulus one. The implicit matrix B has squared root modulus 5/11.
The product M = BE² has trace −82/55 and determinant 5/11. Its eigenvalue
−ρ, where ρ = (41+3√34)/55 > 1, has maximum modulus. The matrix powers
tend to infinity in the induced sup norm.

Scaling the entire history update of **each** step by q = 99/100 moves both
spectra strictly inside the disk. The scaled product retains an eigenvalue
of magnitude q³ρ > 1 and its powers also diverge in norm. This is an algebraic variant, with a changed second row.
It is separate from a drag law or a centered damping scheme. No selector,
time-varying medium or particular physical run is assumed.

### 4. Bed force on an affine strip

`tilted_surface_gauss_balance` uses unit width and factors out gravitational
acceleration. The bed has derivative −b and the surface derivative is g.
Nonnegative endpoint depths imply nonnegative depth throughout the strip and allow an exact trapezoidal volume V. The right
minus left pressure thrust is V(g+b). Subtracting Vg gives the bed force Vb.
A uniform sheet has g = −b and equal thrusts. In a lake at rest g = 0,
the two stages agree and the **net** force vanishes. The bed force alone
can be nonzero. A strip cut by an interior shoreline needs separate treatment.

### 5. Two fluxes on a rectangular crest

`broad_crest_weir_optimum_vs_fwave` maximizes the dimensionless discharge
f/(1+f²/2)^(3/2) over all nonnegative Froude numbers. Its unique maximum
is (2/3)^(3/2) at f = 1. For a positive wet left area a, positive celerity c,
dry right state and 0 ≤ u ≤ c, use the speeds u−c and u+2c.
With the incoming f-wave formula continued to the sonic point, Q = au
holds exactly at u/c = 1/4, yielding (32/33)^(3/2)/4 below capacity.
With gravitational acceleration G > 0 and c² = Ga, the coefficient
is the discharge au divided by √G times the three-halves power of
the specific head a + u²/(2G). The HLL intermediate flux exceeds the
incoming f-wave flux by ac/2 and has its fixed point at u/c = 1. Choosing a
different rule for a stationary wave can change the f-wave endpoint.
The capacity gap is a rating comparison. It does not measure dissipated energy.

## What Lean Does NOT Prove

| Outside the L1 model | Evidence needed |
|---|---|
| Floating-point rounding, cancellation or overflow | L4 enclosures or targeted implementation tests |
| Clamps, dry guards, adaptive switching and alternative sonic branches | L2 engine tests and L3 traces |
| Identification with a deployed code path or a Legendre library | Source correspondence and independent comparison |
| Coupled solver convergence, moving shorelines and general terrain | Additional analysis and numerical experiments |
| Field accuracy, physical validation and regulatory acceptance | Independent engineering evidence |

The [rational controls](falsify/controls.py) independently exercise small
steps, stiff decay, scaled and unscaled products, strip endpoints and a
near-dry crest. They are model controls only.

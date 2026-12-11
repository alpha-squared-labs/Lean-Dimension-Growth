/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.AmbientCurveJets
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.PrimeConeJacobianRank
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceTangentTests
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPolarEvaluation
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars

/-! Choosing a smooth centre for inner projection. All equations in the
vanishing ideal are used in the tangent space. The centre can be chosen
on any prescribed nonempty principal open of the original component. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n d : ℕ}

/-- The tangent space defined by all equations is the annihilator of
the space spanned by their gradients. -/
theorem curveConeTangent_eq_gradientAnnihilator (I : Ideal (Poly k n)) (x : Vec k n) :
    curveConeTangent I x = coordinateAnnihilator
      (Submodule.span k ((fun f : Poly k n ↦ gradientAt f x) '' (I : Set (Poly k n)))) := by
  ext v
  rw [mem_curveConeTangent,mem_coordinateAnnihilator]
  constructor
  · intro van
    let f := dotProductEquiv k (Fin n) v
    have sub : Submodule.span k ((fun q : Poly k n ↦ gradientAt q x) '' (I : Set (Poly k n))) ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q,hq,rfl⟩
      exact (eval_polar_eq_dot_gradient q v x).symm.trans (van q hq)
    exact fun _ hz ↦ sub hz
  · intro van q hq
    exact (eval_polar_eq_dot_gradient q v x).trans (van _ (Submodule.subset_span ⟨q,hq,rfl⟩))

/-- At every point of an irreducible affine set over a perfect field,
the tangent space has dimension at least the dimension of the set. -/
theorem primeSet_tangent_lower [PerfectField k] {S : Set (Vec k n)}
    (prime : (vanishingIdeal k S).IsPrime) (dim : affineDim S = d) {x : Vec k n} (on : x ∈ S) :
    d ≤ finrank k (curveConeTangent (vanishingIdeal k S) x) := by
  classical
  let I := vanishingIdeal k S
  let rows := (fun f : Poly k n ↦ gradientAt f x) '' (I : Set (Poly k n))
  let U := Submodule.span k rows
  obtain ⟨b,inside,span,_⟩ := Submodule.exists_fun_fin_finrank_span_eq k rows
  choose P mem row using inside
  let M := jacobian P x
  have eqRows : M.row = b := funext row
  have rank : M.rank = finrank k U := by rw [←M.finrank_span_range_row,eqRows,span]
  have upper := jacobian_rank_on_primeSet S prime dim P mem x on
  change M.rank+d ≤ n at upper
  have tangent : curveConeTangent I x = coordinateAnnihilator U := curveConeTangent_eq_gradientAnnihilator I x
  change d ≤ finrank k (curveConeTangent I x)
  rw [tangent]
  have total := coordinateAnnihilator_rank U
  omega

/-- A nonempty principal open where the tangent dimension equals the
Krull dimension. For each choice of d+1 coordinates take a polynomial
relation, then a derivative which is nonzero somewhere on the image. -/
theorem primeSet_regularTangentOpen [CharZero k] {S : Set (Vec k n)}
    (prime : (vanishingIdeal k S).IsPrime) (dim : affineDim S = d) :
    ∃ D : Poly k n, D ∉ vanishingIdeal k S ∧ ∀ x ∈ S, eval x D ≠ 0 →
      finrank k (curveConeTangent (vanishingIdeal k S) x) = d := by
  classical
  let I := vanishingIdeal k S
  let T (a : Fin (d+1) → Fin n) := LinearMap.funLeft k k a
  have point : S.Nonempty := Set.ne_empty_iff_nonempty.mp (fun eq ↦ prime.ne_top (eq ▸ vanishingIdeal_empty))
  have test (a : Fin (d+1) → Fin n) : ∃ (Q : Poly k (d+1)) (i : Fin (d+1)),
      linearPullback (T a) Q ∈ I ∧ linearPullback (T a) (pderiv i Q) ∉ I := by
    obtain ⟨P,np,van⟩ := coordinate_equation_of_dimension S (dimAtMost_of_affineDim_le S dim.le) (Nat.lt_succ_self d) a
    obtain ⟨_,tests⟩ := finiteTangentTests P np
    obtain ⟨⟨Q,i⟩,_,relation,_,⟨x,hx,rfl⟩,nz⟩ := tests (T a '' S) (point.image _)
      (by rintro _ ⟨u,hu,rfl⟩; exact van u hu)
    exact ⟨Q,i,fun u hu ↦ (eval_linearPullback _ u Q).trans (relation _ ⟨u,hu,rfl⟩),
      fun h ↦ nz ((eval_linearPullback ..).symm.trans (h x hx))⟩
  choose Q i van good using test
  let D := ∏ a, linearPullback (T a) (pderiv (i a) (Q a))
  have : I.IsPrime := prime
  refine ⟨D,fun h ↦ ?_,fun x hx nz ↦ ?_⟩
  · obtain ⟨a,_,ha⟩ := Ideal.IsPrime.prod_mem_iff.mp (show D ∈ I from h)
    exact good a ha
  · let g (a : Fin (d+1) → Fin n) := gradientAt (Q a) (T a x)
    have active (a) : g a ≠ 0 := by
      have unit : ∏ b, eval x (linearPullback (T b) (pderiv (i b) (Q b))) ≠ 0 := by rwa [←map_prod]
      intro zero
      exact (Finset.prod_ne_zero_iff.mp unit a (Finset.mem_univ _))
        ((eval_linearPullback ..).trans (congrFun zero (i a)))
    have incl : curveConeTangent I x ≤ coordinateTangent g := by
      intro v hv a
      have h := (mem_curveConeTangent I x v).mp hv _ (van a)
      rw [polar_linearPullback,eval_linearPullback,eval_polar_eq_dot_gradient] at h
      exact h
    exact ((Submodule.finrank_mono incl).trans (coordinateTangent_rank g active)).antisymm
      (primeSet_tangent_lower prime dim hx)

/-- Smooth centres can also satisfy a further prescribed nonvanishing
condition. The point belongs to the original set of field-valued points. -/
theorem primeSet_regularTangentPoint [CharZero k] {S : Set (Vec k n)}
    (prime : (vanishingIdeal k S).IsPrime) (dim : affineDim S = d)
    {A : Poly k n} (openSet : A ∉ vanishingIdeal k S) :
    ∃ x ∈ S, eval x A ≠ 0 ∧ finrank k (curveConeTangent (vanishingIdeal k S) x) = d := by
  obtain ⟨D,nd,reg⟩ := primeSet_regularTangentOpen prime dim
  obtain ⟨x,hx,both⟩ : ∃ x ∈ S, eval x (A*D) ≠ 0 := by
    by_contra! zero
    exact (prime.mem_or_mem (show A*D ∈ vanishingIdeal k S from zero)).elim openSet nd
  rw [map_mul] at both
  exact ⟨x,hx,left_ne_zero_of_mul both,reg x hx (right_ne_zero_of_mul both)⟩

/-- A chosen nonempty open of a spanning component contains a nonzero
regular point, even if the given open also contains the vertex. -/
theorem spanningSet_regularCentre [CharZero k] {S : Set (Vec k (n+1))}
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S = ⊤) (dim : affineDim S = d)
    {A : Poly k (n+1)} (openSet : A ∉ vanishingIdeal k S) :
    ∃ p ∈ S, p ≠ 0 ∧ eval p A ≠ 0 ∧ finrank k (curveConeTangent (vanishingIdeal k S) p) = d := by
  have coord : X 0 ∉ vanishingIdeal k S := by
    intro h
    let proj : Vec k (n+1) →ₗ[k] k := LinearMap.proj 0
    have incl : Submodule.span k S ≤ proj.ker := by
      apply Submodule.span_le.mpr
      intro x hx
      change x 0 = 0
      simpa only [aeval_X] using h x hx
    have one : proj (Pi.single 0 1) = 0 := incl (span ▸ Submodule.mem_top)
    simp [proj] at one
  obtain ⟨p,hp,nz,regular⟩ := primeSet_regularTangentPoint prime dim (A:=X 0*A)
    (fun h ↦ (prime.mem_or_mem h).elim coord openSet)
  rw [map_mul,eval_X] at nz
  exact ⟨p,hp,fun h ↦ left_ne_zero_of_mul nz (congrFun h 0),right_ne_zero_of_mul nz,regular⟩

/-- The radial vector is tangent at each point of a cone, for the
ideal of all its equations, including inhomogeneous representatives. -/
theorem conePoint_mem_tangent [Infinite k] {S : Set (Vec k n)} (scale : ∀ c : k, ∀ x ∈ S, c • x ∈ S)
    {x : Vec k n} (on : x ∈ S) : x ∈ curveConeTangent (vanishingIdeal k S) x := by
  apply (mem_curveConeTangent ..).mpr
  intro f hf
  obtain ⟨g,val,diff⟩ := affineLine_polar_evaluation f x x
  have zero : g = 0 := Polynomial.funext fun t ↦
    (val t).trans ((hf _ (show x+t • x ∈ S by simpa [add_smul] using scale (1+t) x on)).trans (by simp))
  simpa [zero] using (diff 0).symm

end DimensionGrowth

/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneComponents
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Reducing the plane curve estimate to closed, geometrically irreducible
plane equations. No Galois stability is needed for the intermediate pieces. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

def planePhaseFinite {K : Type} [Field K] (S : Set (Vec K 2)) : Prop :=
  ∀ y : K,{x | x∈S ∧ x (Fin.last 1)=y}.Finite

def planePhaseBound {k : Type} [Field k] [Fintype k] (S : Set (Vec (Alg k) 2)) (C : ℝ) : Prop :=
  ∀ ψ : AddChar k ℂ,ψ≠1 → ‖topTwistMaskedSum S (X (Fin.last 1)) ψ‖≤C*Real.sqrt (residueSize k)

def TopTwistGeometricPlaneEquation : Prop :=
  ∀ d : ℕ,∃ (C : ℝ) (p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ P : Poly (Alg k) 2,Irreducible P → P.totalDegree≤d →
      planePhaseFinite (affinePlaneZeros P) → planePhaseBound (affinePlaneZeros P) C

theorem planePhase_sqrt_one (k : Type) [Field k] [Fintype k] : 1≤Real.sqrt (residueSize k) :=
  Real.one_le_sqrt.mpr (by unfold residueSize;exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos))

private theorem finite_on_subset {K : Type} [Field K] {S T : Set (Vec K 2)}
    (finite : planePhaseFinite S) (sub : T⊆S) : planePhaseFinite T :=
  fun y ↦ (finite y).subset fun _ h ↦ ⟨sub h.1,h.2⟩

private theorem irreduciblePiece (closed : TopTwistGeometricPlaneEquation) (d b : ℕ) :
    ∃ (C : ℝ) (p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (P : Poly (Alg k) 2) (S : Set (Vec (Alg k) 2)),Irreducible P → P.totalDegree≤d →
        complexity S b → S⊆affinePlaneZeros P → planePhaseFinite S → planePhaseBound S C := by
  obtain ⟨A,p,ap,estimate⟩ := closed d
  obtain ⟨c,complement⟩ := constructibleComplement_bound 2 b
  let z := 2+(d+1)+1
  obtain ⟨E,ep,error⟩ := finiteConstructible_card (max b (z+c+z*c)) 2
  refine ⟨A+E,p,by linarith,?_⟩
  intro k _ _ prime P S irr deg cx sub fibres ψ nt
  let Z := affinePlaneZeros P
  have cz := affinePlaneZeros_complexity deg
  have scale := planePhase_sqrt_one k
  rcases planeCurve_constructible_finite_or_cofinite irr S cx sub with finite | finite
  · have small := (topTwistMaskedSum_le_finite S (X (Fin.last 1)) ψ finite).trans
        (error (Alg k) S (cx.enlarge (le_max_left ..)) finite).2
    exact small.trans (by nlinarith [mul_le_mul_of_nonneg_left scale (show 0≤A+E by linarith)])
  have extra : complexity (Z\S) (z+c+z*c) := cz.inter (complement _ S cx)
  have small := (topTwistMaskedSum_le_finite (Z\S) (X (Fin.last 1)) ψ finite).trans
    (error (Alg k) _ (extra.enlarge (le_max_right ..)) finite).2
  have finiteZ : planePhaseFinite Z := fun y ↦ ((fibres y).union finite).subset (by
    rintro x ⟨on,atY⟩
    by_cases hx : x∈S
    · exact Or.inl ⟨hx,atY⟩
    exact Or.inr ⟨on,hx⟩)
  have main := estimate k prime P irr deg finiteZ ψ nt
  have split := topTwistMaskedSum_partition Z S (X (Fin.last 1)) ψ
  rw [Set.inter_eq_right.mpr sub] at split
  rw [show topTwistMaskedSum S (X (Fin.last 1)) ψ=topTwistMaskedSum Z (X (Fin.last 1)) ψ-
          topTwistMaskedSum (Z\S) (X (Fin.last 1)) ψ by rw [split,add_sub_cancel_right]]
  exact (norm_sub_le ..).trans (by nlinarith [mul_le_mul_of_nonneg_left scale (show 0≤E by linarith)])

private theorem planeUnit_empty {K : Type} [Field K] {P : Poly K 2} (unit : IsUnit P) :
    affinePlaneZeros P=∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ↦ (unit.map (eval x)).ne_zero

private theorem unit_of_zeroDegree {K : Type} [Field K] {P : Poly K 2} (nz : P≠0)
    (deg : P.totalDegree=0) : IsUnit P := by
  have eq := totalDegree_eq_zero_iff_eq_C.mp deg
  have scalar : P.coeff 0≠0 := fun h ↦ nz (eq.trans (by simp [h]))
  exact eq ▸ scalar.isUnit.map C

private theorem planeEmptyBound {k : Type} [Field k] [Fintype k] (S : Set (Vec (Alg k) 2))
    (empty : S⊆∅) (A : ℝ) (pos : 0≤A) : planePhaseBound S A := by
  rw [Set.subset_empty_iff.mp empty]
  intro ψ _
  simpa [topTwistMaskedSum,phaseSum,geomGrid] using mul_nonneg pos (Real.sqrt_nonneg (residueSize k))

private theorem boundedEquationPieces (closed : TopTwistGeometricPlaneEquation) (d b : ℕ) :
    ∃ (C : ℝ) (p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (P : Poly (Alg k) 2) (S : Set (Vec (Alg k) 2)),P≠0 → P.totalDegree≤d →
        complexity S b → S⊆affinePlaneZeros P → planePhaseFinite S → planePhaseBound S C := by
  induction d generalizing b with
  | zero =>
    refine ⟨1,0,zero_lt_one,?_⟩
    intro k _ _ _ P S nz deg _ sub _
    exact planeEmptyBound S ((planeUnit_empty (unit_of_zeroDegree nz (by omega))) ▸ sub) 1 zero_le_one
  | succ d ih =>
    let z := 2+(d+1+1)+1
    obtain ⟨c,complement⟩ := constructibleComplement_bound 2 z
    obtain ⟨A,p,ap,component⟩ := irreduciblePiece closed (d+1) (b+z+b*z)
    obtain ⟨L,l,lp,rest⟩ := ih (b+c+b*c)
    refine ⟨A+L,max p l,add_pos ap lp,?_⟩
    intro k _ _ prime P S nz deg cx sub fibres
    by_cases unit : IsUnit P
    · exact planeEmptyBound S (planeUnit_empty unit ▸ sub) _ (add_pos ap lp).le
    obtain ⟨F,irr,R,eq⟩ := WfDvdMonoid.exists_irreducible_factor unit nz
    have nr : R≠0 := fun h ↦ nz (eq.trans (by simp [h]))
    have degrees : F.totalDegree+R.totalDegree≤d+1 := by rwa [eq,totalDegree_mul_of_isDomain irr.ne_zero nr] at deg
    have pos : 0<F.totalDegree := Nat.pos_of_ne_zero fun h ↦ irr.not_isUnit (unit_of_zeroDegree irr.ne_zero h)
    have cf : complexity (affinePlaneZeros F) z := affinePlaneZeros_complexity (d:=d+1) (by omega)
    let Z := affinePlaneZeros F
    have onRest : S\Z⊆affinePlaneZeros R := by
      rintro x ⟨hx,nf⟩
      have v := sub hx
      change eval x P=0 at v
      rw [eq,map_mul] at v
      exact (mul_eq_zero.mp v).resolve_left nf
    have fst := component k ((le_max_left ..).trans_lt prime) F (S∩Z) irr (by omega)
      (cx.inter cf) Set.inter_subset_right (finite_on_subset fibres Set.inter_subset_left)
    have snd := rest k ((le_max_right ..).trans_lt prime) R (S\Z) nr (by omega)
      (cx.inter (complement _ Z cf)) onRest (finite_on_subset fibres Set.sdiff_subset)
    intro ψ nt
    rw [topTwistMaskedSum_partition S Z]
    exact (norm_add_le ..).trans (by rw [add_mul];exact add_le_add (fst ψ nt) (snd ψ nt))

theorem topTwist_planeCurve_of_geometricEquation (closed : TopTwistGeometricPlaneEquation) :
    TopTwistPlaneCurveProjection := by
  intro b
  obtain ⟨C,p,cp,estimate⟩ := boundedEquationPieces closed (b*b) b
  refine ⟨C,p,cp,?_⟩
  intro k _ _ prime S cx _ dim fibres
  obtain ⟨P,nz,degree,van⟩ := bounded_equation_of_dim_lt S cx
    (dimAtMost_of_affineDim_le (d:=1) S (by simpa using dim.le)) (by decide)
  exact estimate k prime P S nz degree cx van fibres

end DimensionGrowth

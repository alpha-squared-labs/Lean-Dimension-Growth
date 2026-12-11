/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCoinvariantsInput
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseCurveTraceFormulaStatement
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.KroneckerEigenvalueBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementDegree


/-! The closed-point Frobenius and pointwise mixedness of the representation sheaf in Weil II 1.8.1. -/

public noncomputable section
open Matrix CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : BigEtaleSite.{0}) (X : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [IsNoetherian X.obj] [Fact ℓ.Prime]


variable {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [ConnectedSpace X.obj]
  (x : GeometricPoint X.obj) {r : ℕ} (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[ℓ])
  (hρ : Continuous ρ)
local notation "F" => LAdicSheaf.representationSheaf B X x ρ hρ

/-- The characteristic polynomial of geometric Frobenius on the rational stalk of the representation sheaf. -/
def representationStalkPolynomial (v : closedPoints X.obj) : Polynomial ℚ_[ℓ] :=
  (LAdicSheaf.rationalStalkFrobenius B X ℓ (F) v.val (finite_residueField f v.val v.property)).charpoly

/-- Weil II's pointwise mixedness predicate on the representation of the arithmetic fundamental group. -/
def representationPointwiseMixed (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ) : Prop :=
  IsPointwiseMixedOfWeightLE f x (Fintype.card k) ι w ρ

/-- The closed-point geometric Frobenius used in the representation characteristic polynomial. -/
def representationClosedFrobenius (v : closedPoints X.obj) : EtaleFundamentalGroup X.obj x :=
  geometricFrobeniusFamily f x v

theorem representationStalkPolynomial_eq (v : closedPoints X.obj) :
    representationStalkPolynomial B X ℓ f x ρ hρ v = (ρ (representationClosedFrobenius B X f x v)).val.charpoly :=
  charpoly_rationalStalkFrobenius_representationSheaf_eq B X x f ρ hρ v

theorem representationPointwiseMixed_stalk (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ)
    (mixed : representationPointwiseMixed B X ℓ f x ρ ι w) (v : closedPoints X.obj) (z : ℂ)
    (hz : ((representationStalkPolynomial B X ℓ f x ρ hρ v).map ι).IsRoot z) :
    ∃ a : ℤ, a ≤ w ∧ ‖z‖ = (Fintype.card k : ℝ) ^ (((residueDegree f v.val : ℤ) * a : ℝ) / 2) := by
  rw [representationStalkPolynomial_eq] at hz
  exact mixed v z hz

omit [AlgebraicGeometry.IsNoetherian X.obj] in
/-- Geometric connectedness supplies a lift of the inverse Frobenius of k.
At each closed point the residue degree specifies its power modulo the geometric group. -/
theorem exists_representationClosedFrobenius_lift (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))]
    (p n : ℕ) [Fact p.Prime] [CharP k p] (hq : Fintype.card k = p ^ n) :
    ∃ φ : EtaleFundamentalGroup X.obj x,
      etaleFundamentalGroupMap f x φ = (finiteFieldFrobenius p n hq (x.map f))⁻¹ ∧
      ∀ v : closedPoints X.obj, (φ ^ residueDegree f v.val)⁻¹ * representationClosedFrobenius B X f x v ∈
        (etaleFundamentalGroupMap f x).toMonoidHom.ker := by
  obtain ⟨φ,hφ⟩ := exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv p n hq f x Ω
  refine ⟨φ, hφ, fun v => ?_⟩
  have := finite_residueField f v.val v.property
  exact inv_pow_mul_geometricFrobeniusFamily_mem_ker p n hq f x v φ hφ

/-- Stacks 03V2 for a lisse sheaf on a smooth curve, with the upstream universe and coefficient conventions. -/
def LisseCurveTraceInput : Prop := LisseCurveTraceFormulaInput.{0}

/-- The trace of the N-th power of geometric Frobenius on a rational stalk, before summing over points. -/
def lisseClosedPointTracePower (coeff : LAdicSheaf.{0,1} B X ℓ) (v : closedPoints X.obj) (N : ℕ) : ℚ_[ℓ] :=
  LinearMap.trace ℚ_[ℓ] _ (LAdicSheaf.rationalStalkFrobenius B X ℓ coeff v.val
    (finite_residueField f v.val v.property) ^ N)

/-- On the original representation sheaf, the trace used by 03V2 is that of the
corresponding power of the closed-point matrix, with its full multiplicity. -/
theorem representationClosedPointTracePower (v : closedPoints X.obj) (N : ℕ) :
    lisseClosedPointTracePower B X ℓ f (F) v N = ((ρ (representationClosedFrobenius B X f x v)).val ^ N).trace :=
  trace_rationalStalkFrobenius_representationSheaf_pow B X x f ρ hρ v N

/-- Pointwise mixedness bounds the actual stalk trace over an extension of degree N
by the rank times q^(Nw/2), including negative weights. -/
theorem representationClosedPointTracePower_norm (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ)
    (mixed : representationPointwiseMixed B X ℓ f x ρ ι w) (v : closedPoints X.obj)
    (N : ℕ) (dvd : residueDegree f v.val ∣ N) :
    ‖ι (lisseClosedPointTracePower B X ℓ f (F) v (N / residueDegree f v.val))‖ ≤
      (r : ℝ) * (Fintype.card k : ℝ) ^ ((N : ℝ) * w / 2) := by
  let d := residueDegree f v.val
  let M := (ρ (representationClosedFrobenius B X f x v)).val
  have hq : (1 : ℝ) ≤ Fintype.card k := by exact_mod_cast Fintype.card_pos (α := k)
  have root (z : ℂ) (hz : (M.charpoly.map ι).IsRoot z) :
      ‖z‖ ≤ (Fintype.card k : ℝ) ^ ((d : ℝ) * w / 2) := by
    obtain ⟨a,ha,eq⟩ := mixed v z hz
    rw [eq]
    apply Real.rpow_le_rpow_of_exponent_le hq
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (Nat.cast_nonneg _)) (by norm_num)
  have bound := norm_map_trace_pow_le_of_forall_isRoot ι M (Real.rpow_nonneg (Nat.cast_nonneg _) _) root (N / d)
  rw [representationClosedPointTracePower]
  refine bound.trans_eq (congrArg ((r : ℝ) * ·) ?_)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have scale : (d : ℝ) * (N / d : ℕ) = N := by exact_mod_cast Nat.mul_div_cancel' dvd
  congr 1
  linear_combination (w : ℝ) / 2 * scale

variable [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]

omit [ConnectedSpace X.obj] in
/-- The closed-point terms in 03V2, on the stalks used for the local weights. -/
theorem lisseClosedPointTracePower_formula (trace : LisseCurveTraceInput)
    (j : CompactificationOf (Over.mk f)) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q) (hℓ : ℓ ≠ p)
    (coeff : LAdicSheaf.{0,1} B X ℓ) (lisse : coeff.IsLisse) (N : ℕ) (pos : 0 < N) :
    ∑ᶠ (v : closedPoints X.obj) (_ : residueDegree f v.val ∣ N), (residueDegree f v.val : ℚ_[ℓ]) *
      lisseClosedPointTracePower B X ℓ f coeff v (N / residueDegree f v.val) =
    ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i * LinearMap.trace ℚ_[ℓ] _
      ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j Ω p q hcard coeff (i : ℤ)).hom ^ N) :=
  trace B X ℓ k f j Ω p q hcard hℓ coeff lisse N pos

end DimensionGrowth.Deligne

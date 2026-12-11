/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveConstantCoefficientTrace
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveConstantCoefficientTrace

/-! Equivariant integral comparison between every finite constant H¹ layer of a
proper smooth curve and the same quotient of its Jacobian Tate module. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CurveGraph Stacks.EtaleCohomology Stacks.AbelianGroup Stacks.Kummer
open scoped Pointwise CategoryTheory.MonObj
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {K : Type} [Field K] [IsAlgClosed K] {C : Scheme.{0}} (f : C ⟶ Spec (.of K))
    [IsCurve K f] [IsProper f] [Smooth f] (t : topologicalKrullDim C ≤ 1)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) (n : ℕ)
local notation "P" => picardDegreeZero K f t
local notation "T" => tateModule (P) ℓ
local notation "N" => ((ℓ : ℤ_[ℓ]) ^ n) • (⊤ : Submodule ℤ_[ℓ] (T))
local notation "H" => Sheaf.H.{1} (etaleConstantSheaf.{0,0} C (ZMod (ℓ^n))) 1
local notation "g" φ:arg w:arg => picardDegreeZeroPullback f t φ w
local notation "d₀" => picardDegreeZero_divisible f t hℓ

include hℓ in
/-- One identification at this precision intertwines all endomorphisms of the
curve over the base field. This retains the operator on each character space. -/
theorem exists_curveFirstTateQuotient :
    ∃ E : (T) ⧸ (N) ≃+ H, ∀ (φ : C ⟶ C) (w : φ ≫ f = f) x,
      E (Submodule.mapQ (N) (N) (tateModuleMap ℓ (g φ w)) (pow_smul_top_le_comap_tateModuleMap n (g φ w)) x) =
        etaleConstantCohomologyPullback φ (ZMod (ℓ^n)) 1 (E x) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hn : IsUnit (((ℓ^n : ℕ)) : K) := by rw [Nat.cast_pow]; exact hℓ.pow n
  obtain ⟨ζ, hz⟩ := exists_isPrimitiveRoot_of_isUnit hn
  have hn0 := ne_zero_of_isUnit_natCast hn
  have hX := isUnit_natCast_globalSections C (ℓ^n) f hn
  have hs := surjective_sheafH_map_powMap_zero.{1,0,0} C (n := ℓ^n)
    (exists_pow_eq_globalUnit C (ℓ^n) f (Nat.pos_of_ne_zero hn0))
  let hToP := (sheafHRootsOfUnityConstantAddEquiv f hz hn0 1).trans
    ((h1RootsOfUnityAddEquivPicardTorsion.{1,0,0} C (ℓ^n) hn0 hX hs).trans (torsionByNatCastPowEquiv _ ℓ n))
  let tToP := (tateQuotientEquiv (d₀) n).trans (picardDegreeZeroTorsionEquiv f t ℓ n)
  refine ⟨tToP.trans hToP.symm,?_⟩
  intro φ w x
  let op := Stacks.Picard.torsionByRestrict (A := Stacks.Picard.ofScheme C)
    (Stacks.Picard.schemePullbackClassHom φ) ((ℓ : ℤ)^n)
  have co (y : H) : hToP (etaleConstantCohomologyPullback φ (ZMod (ℓ^n)) 1 y) = op (hToP y) := by
    apply Subtype.ext
    change ((h1RootsOfUnityAddEquivPicardTorsion.{1,0,0} C (ℓ^n) hn0 hX hs
      (sheafHRootsOfUnityConstantAddEquiv f hz hn0 1
        (etaleConstantCohomologyPullback φ (ZMod (ℓ^n)) 1 y)) : Stacks.Picard.ofScheme C)) =
      Stacks.Picard.schemePullbackClassHom φ (h1RootsOfUnityAddEquivPicardTorsion.{1,0,0} C (ℓ ^ n)
        hn0 hX hs (sheafHRootsOfUnityConstantAddEquiv f hz hn0 1 y))
    rw [Stacks.EtaleCohomology.sheafHRootsOfUnityConstantAddEquiv_etaleConstantCohomologyPullback hz hn0 f φ w]
    exact h1RootsOfUnityAddEquivPicardTorsion_naturality.{1,0,0} φ (ℓ^n) hn0 hX hX hs hs _
  change hToP.symm (tToP _) = _
  apply hToP.injective
  rw [hToP.apply_symm_apply,co]
  change (picardDegreeZeroTorsionEquiv f t ℓ n) (tateQuotientEquiv (d₀) n _) =
    op (hToP (hToP.symm (tToP x)))
  rw [hToP.apply_symm_apply,tateQuotientEquiv_mapQ]
  apply Subtype.ext
  change (Stacks.GluePicard.picardModelAddEquiv C.toRingedSpace).symm
      (schemePicardPullbackHom φ ((tateQuotientEquiv (d₀) n x).val.val)) =
    Stacks.Picard.schemePullbackClass φ
      ((Stacks.GluePicard.picardModelAddEquiv C.toRingedSpace).symm ((tateQuotientEquiv (d₀) n x).val.val))
  simp [schemePicardPullbackHom]

end DimensionGrowth.Fourier

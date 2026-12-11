/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzClosedHilbertFlat
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilFieldMember
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcDescent
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! Descent of the closed-fibre Hilbert criterion to Katz's original field.
The Euler characteristics are taken on the actual geometric parameter fibres. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Ample
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
local notation "Lineₖ" => Spec (CommRingCat.of (Polynomial k))
local notation "LineΩ" => Spec (CommRingCat.of (Polynomial Ω))
local notation "β" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k Ω)))

private theorem parameter_comp_lineExtension (t : Ω) :
    pencilParameter t ≫ (β) = pencilFieldParameter (k := k) t := by
  rw [pencilParameter, pencilFieldParameter, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x ↦ Polynomial.eval_map (p := x) (algebraMap k Ω) t

/-- Over any field, one algebraically closed extension suffices. Each closed
fibre can be computed in any cartesian presentation over that extension. -/
theorem projective_flat_of_geometricFibreEuler [IsAlgClosed Ω] {Y : Scheme.{0}}
    (q : Y ⟶ (Lineₖ)) (hq : IsProjectiveMorphism q) (L : Y.Modules) [IsInvertibleModule Y L]
    (amp : IsAmple Y L) (W : Ω → Scheme.{0}) (a : ∀ t, W t ⟶ Y) (b : ∀ t, W t ⟶ Spec (.of Ω))
    (sq : ∀ t, IsPullback (a t) (b t) q (pencilFieldParameter (k := k) t)) (χ : ℕ → ℤ)
    (same : have := isProper_of_isProjectiveMorphism q hq
      ∀ t : Ω, ∃ N : ℕ, ∀ j ≥ N, pencilFibreEuler q L (a t) (b t) (sq t) j = χ j) :
    Flat q := by
  let p := pullback.fst q (β)
  let q' := pullback.snd q (β)
  let L' := (Scheme.Modules.pullback p).obj L
  have hff : (Polynomial.mapRingHom (algebraMap k Ω)).FaithfullyFlat := by
    let := Polynomial.algebra k Ω
    exact RingHom.FaithfullyFlat.isStableUnderBaseChange k Ω (Polynomial k) (Polynomial Ω)
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  obtain ⟨hβ, hs⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k Ω)))).mpr hff
  apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Flat)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := (β)) ⟨⟨hs, hβ⟩, inferInstance⟩
  have hp : IsAffineHom p := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom (β))
  have hq' := hq.baseChange (β)
  have := isProper_of_isProjectiveMorphism q hq
  have := isProper_of_isProjectiveMorphism q' hq'
  have w (t : Ω) : a t ≫ q = (b t ≫ pencilParameter t) ≫ (β) := by
    rw [Category.assoc, parameter_comp_lineExtension, (sq t).w]
  let a' (t : Ω) := pullback.lift (a t) (b t ≫ pencilParameter t) (w t)
  have sq' (t : Ω) : IsPullback (a' t) (b t) q' (pencilParameter t) := by
    apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback q (β))
    simpa only [a', pullback.lift_fst, parameter_comp_lineExtension] using sq t
  apply projective_flat_of_closedFibreEuler q' hq' L' (sectionPolarization_ample p L amp) W a' b sq' χ
  intro _ t
  obtain ⟨N, hN⟩ := same t
  refine ⟨N, fun j hj ↦ Eq.trans ?_ (hN j hj)⟩
  have : IsProper (b t) := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) (sq t) inferInstance
  have := restrictedPower_coherent (b t) (a' t) L' (j : ℤ)
  have := restrictedPower_coherent (b t) (a t) L (j : ℤ)
  let D := tensorPowModule Y L (j : ℤ)
  let e := (Scheme.Modules.pullback (a' t)).mapIso
    (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso p L j).symm ≪≫
      (Scheme.Modules.pullbackComp (a' t) p).app D ≪≫
      eqToIso (congrArg (fun m ↦ (Scheme.Modules.pullback m).obj D)
        (show a' t ≫ p = a t from pullback.lift_fst ..))
  exact eulerCharacteristic_eq_of_iso Ω (b t) e

end DimensionGrowth.Katz

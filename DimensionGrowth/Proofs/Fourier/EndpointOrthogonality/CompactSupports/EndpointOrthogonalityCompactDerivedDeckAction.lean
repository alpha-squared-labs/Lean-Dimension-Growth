/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtalePivotParameters
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactCharacterRetract

/-! An averaging projector lifts triviality of deck scalars on all higher
images to an equality of actual bounded-below derived morphisms. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X B : Scheme.{0}} {p : X ⟶ B} (C : TauCeti.Compactification p)
    {R : Type} [CommRing R] (F : ModSheaf X R)

/-- Invertibility can be tested on the classical compact higher images of a
sheaf in degree zero, since the negative cohomology sheaves vanish. -/
theorem compactImage_isIso_of_higher (u : F ⟶ F)
    (h : ∀ d : ℕ, IsIso ((chartCompactHigherImage C R d).map u)) :
    IsIso ((chartCompactImage C R).map u) := by
  apply (DerivedCategory.Plus.isIso_iff _).mpr
  intro i
  cases i with
  | negSucc d =>
    have : ((chartCompactImage C R).obj F).IsGE 0 :=
      boundedRightDerived_nonnegative (push C.p R) ((extensionByZero C.j R).obj F)
    have hz := DerivedCategory.Plus.isZero_homology_of_isGE ((chartCompactImage C R).obj F) 0
      (Int.negSucc d) (by omega)
    exact hz.isIso hz _
  | ofNat d =>
    let e : chartCompactImage C R ⋙ DerivedCategory.Plus.homologyFunctor (ModSheaf B R) d ≅
        chartCompactHigherImage C R d :=
      Functor.isoWhiskerLeft (extensionByZero C.j R)
        (Stacks.DerivedIndexing.rightDerivedIso (push C.p R) d).symm
    exact (NatIso.isIso_map_iff e u).mpr (h d)

/-- The finite additive group may act at many different cohomological
degrees. Its normalized average is invertible on the derived image as soon
as each higher image has trivial scalar action. -/
theorem compactImage_deck_fixed {G : Type} [AddCommGroup G] [Fintype G]
    (χ : AddChar G R) (unit : IsUnit (Fintype.card G : R))
    (fixed : ∀ (d : ℕ) (a : G), χ a • 𝟙 ((chartCompactHigherImage C R d).obj F) = 𝟙 _)
    (a : G) : (chartCompactImage C R).map (χ a • 𝟙 F) = 𝟙 _ := by
  classical
  let c : R := ↑unit.unit⁻¹
  let avg : R := c * ∑ b, χ b
  have hc : c * (Fintype.card G : R) = 1 := by
    rw [← unit.unit_spec]
    exact unit.unit.inv_mul
  have absorb : χ a * avg = avg := by
    change χ a * (c * _) = c * _
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    simp only [← AddChar.map_add_eq_mul]
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ ↦ rfl)
  have iso : IsIso ((chartCompactImage C R).map (avg • 𝟙 F)) := by
    apply compactImage_isIso_of_higher
    intro d
    let H := (push C.p R).rightDerived d
    have : Functor.Linear R (push C.p R) := ⟨fun _ _ ↦ rfl⟩
    have : Functor.Linear R H := Stacks.DerivedLinear.rightDerived_linear _ _
    change IsIso (H.map ((extensionByZero C.j R).map (avg • 𝟙 F)))
    rw [extensionByZero_smul_identity,Functor.map_smul,H.map_id]
    let Y := (chartCompactHigherImage C R d).obj F
    change IsIso (avg • 𝟙 Y)
    have h : avg • 𝟙 Y = 𝟙 Y := by
      rw [show avg = c * ∑ b, χ b from rfl,mul_smul,Finset.sum_smul]
      simp only [show ∀ b, χ b • 𝟙 Y = 𝟙 Y from fixed d,Finset.sum_const,Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul R,smul_smul,hc,one_smul]
    rw [h]
    infer_instance
  apply (cancel_mono ((chartCompactImage C R).map (avg • 𝟙 F))).mp
  rw [Category.id_comp,← Functor.map_comp,Linear.smul_comp,Category.id_comp,smul_smul,absorb]

end DimensionGrowth.EndpointOrthogonality

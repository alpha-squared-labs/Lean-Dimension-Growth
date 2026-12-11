/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldEnlargementLattices
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportRestrictScalarsComp
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ThickeningInvariance

/-! Identity and composition of finite coefficient extensions on a
positive precision of bounded constructible complexes. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] (m : ℕ)
    {E F G : IntermediateField ℚ_[2] (PadicAlgCl 2)} (ef : E ≤ F) (fg : F ≤ G)
local notation "i" h:arg n:arg => extensionLevelInclusion h n
local notation "A" K:arg n:arg => extensionIntegerLevel K n
local notation "P" K:arg n:arg => vectorBoundedConstructible k m (A K n)

/-- The actual integral quotient maps form a directed system. -/
theorem extensionLevelInclusion_comp (n : ℕ) :
    i (ef.trans fg) n = (i fg n).comp (i ef n) := by
  apply RingHom.ext
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem extensionLevelInclusion_refl (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) (n : ℕ) :
    i (le_refl E) n = RingHom.id (A E n) := by
  apply RingHom.ext
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

variable [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F] [FiniteDimensional ℚ_[2] G]
local notation "flat" h:arg n:arg => (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat h n)).1
local notation "ind" h:arg n:arg => boundedConstructibleFlatExtend (i h n) (flat h n) k m
local notation "res" h:arg n:arg => boundedConstructibleFiniteRingRestrict (i h n) k m
local notation "ad" h:arg n:arg => boundedConstructibleFlatAdjunction (i h n) (flat h n) k m
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))

/-- The canonical comparison of direct and iterated scalar extension is
obtained from restriction along the composite and uniqueness of the left adjoint. -/
def extensionLevelFlatExtendComp (n : ℕ) : (ind ef n) ⋙ (ind fg n) ≅ (ind (ef.trans fg) n) := by
  let f := i ef n
  let g := i fg n
  let h := i (ef.trans fg) n
  let e := etaleModuleRestrictScalarsComp f g h (extensionLevelInclusion_comp ef fg n) (V)
  let d := mapDerivedCategoryPlusCompIso _ _ ≪≫ mapDerivedCategoryPlusNatIso e
  let u : (res fg n) ⋙ (res ef n) ≅ (res (ef.trans fg) n) :=
    ((P E n).fullyFaithfulι.whiskeringRight _).preimageIso (Functor.isoWhiskerLeft (P G n).ι d)
  exact (((ad ef n).comp (ad fg n)).ofNatIsoRight u).leftAdjointUniq (ad (ef.trans fg) n)

/-- Extending scalars along the identity acts as the identity on the
original finite-precision bounded constructible category. -/
def extensionLevelFlatExtendId (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E] (n : ℕ) :
    (ind (le_refl E) n) ≅ 𝟭 (P E n).FullSubcategory := by
  let f := i (le_refl E) n
  let v := ModuleCat.restrictScalarsId'.{1} f (extensionLevelInclusion_refl E n)
  let e : etaleModuleRestrictScalars f (V) ≅ 𝟭 _ :=
    NatIso.ofComponents (fun M ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (Functor.isoWhiskerLeft M.obj v ≪≫ Functor.rightUnitor _)) (fun _ ↦ by ext; rfl)
  let d := mapDerivedCategoryPlusNatIso e ≪≫ Functor.mapDerivedCategoryPlusIdIso
  let u : (res (le_refl E) n) ≅ 𝟭 _ :=
    ((P E n).fullyFaithfulι.whiskeringRight _).preimageIso (Functor.isoWhiskerLeft (P E n).ι d)
  exact ((ad (le_refl E) n).ofNatIsoRight u).leftAdjointUniq Adjunction.id

end DimensionGrowth.Fourier

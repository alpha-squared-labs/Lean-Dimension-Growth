/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerverseLineTorsion
import all DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerverseLineTorsion
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-! The largest constructible subobject supported away from a prescribed
family of geometric points, as needed for support-dimension truncation. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] moduleCat_hasLimitsOfSize
variable (Λ : Type) [CommRing Λ] [Finite Λ] {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
local notation "Mod" => ModuleCat.{1} Λ
local notation "Eₛ" => EtaleModules.{0,0} Λ X
local notation "G" s:arg => (Scheme.pointSmallEtale (GeometricPoint.hom s)).sheafFiber (A := Mod)

omit [Finite Λ] [AlgebraicGeometry.IsNoetherian X] in
private theorem zero_moduleStalk_iff (s : GeometricPoint X) (F : Eₛ) :
    IsZero ((G s).obj F) ↔ IsZero ((smallEtaleStalkAb s.hom).obj ((etaleModuleForgetAb.{0,0} Λ X).obj F)) := by
  let V := forget₂ (Mod) AddCommGrpCat.{1}
  have : PreservesColimits V := ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} Λ
  let e := ((Scheme.pointSmallEtale s.hom).sheafFiberCompIso V).app F
  constructor
  · intro h
    exact (V.map_isZero h).of_iso e
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    exact V.map_injective ((h.of_iso e.symm).eq_of_src _ _)

omit [AlgebraicGeometry.IsNoetherian X] in
/-- Vanishing on a family of geometric points detects the dimension of the
support when the family runs over all points of greater residue dimension. -/
@[expose] def stalksZeroOn (W : Set (GeometricPoint X)) (F : Eₛ) : Prop :=
  ∀ s ∈ W, IsZero ((smallEtaleStalkAb s.hom).obj ((etaleModuleForgetAb.{0,0} Λ X).obj F))

/-- For an arbitrary family of geometric points, a constructible sheaf has
a largest subobject with zero stalks on that family. The quotient receives
only zero morphisms from other sheaves with this vanishing. -/
theorem constructibleStalkSupportDecomposition (W : Set (GeometricPoint X))
    (F : Eₛ) (hc : IsConstructibleEtaleModule Λ F) :
    ∃ S : ShortComplex (Eₛ), S.X₂ = F ∧ S.ShortExact ∧ IsConstructibleEtaleModule Λ S.X₁ ∧
      IsConstructibleEtaleModule Λ S.X₃ ∧ stalksZeroOn Λ W S.X₁ ∧
      ∀ P : Eₛ, stalksZeroOn Λ W P → ∀ f : P ⟶ S.X₃, f = 0 := by
  let D (s : W) := (Scheme.pointSmallEtale s.val.hom).skyscraperSheaf ((G s.val).obj F)
  let u : F ⟶ ∏ᶜ D := Pi.lift fun s ↦ (Scheme.pointSmallEtale s.val.hom).skyscraperSheafAdjunction.unit.app F
  let S := ShortComplex.mk (kernel.ι u) (Abelian.factorThruImage u) (by
    rw [← cancel_mono (Abelian.image.ι u), Category.assoc, Abelian.image.fac, kernel.condition, zero_comp])
  have ex : S.ShortExact := kernelImage_shortExact u
  let C := IsConstructibleEtaleModule (X := X) Λ
  have : C.IsSerreClass := constructibleSerre Λ X
  have : Mono S.f := ex.mono_f
  have : Epi S.g := ex.epi_g
  refine ⟨S,rfl,ex,C.prop_of_mono S.f hc,C.prop_of_epi S.g hc,?_,?_⟩
  · intro p hp
    let s : W := ⟨p,hp⟩
    let I := G p
    let a := (Scheme.pointSmallEtale p.hom).skyscraperSheafAdjunction (A := Mod)
    have component : u ≫ Pi.π D s = a.unit.app F := by simp [u, a, s, D]
    have : Mono (I.map (a.unit.app F)) := @IsSplitMono.mono _ _ _ _ _
      (IsSplitMono.mk' ⟨a.counit.app (I.obj F), a.left_triangle_components F⟩)
    have : Mono (I.map u) := mono_of_mono_fac ((I.map_comp u (Pi.π D s)).symm.trans (congrArg I.map component))
    have : PreservesFiniteLimits I := by
      let : AB5OfSize.{0,0} (Mod) := AB5OfSize_of_univLE.{0,0,1,1} _
      dsimp [I]
      infer_instance
    exact (zero_moduleStalk_iff Λ p S.X₁).mp ((isZero_kernel_of_mono _).of_iso (PreservesKernel.iso I u))
  · intro P vanish f
    apply (cancel_mono (Abelian.image.ι u)).mp
    rw [zero_comp]
    apply Pi.hom_ext
    intro s
    let adj := (Scheme.pointSmallEtale s.val.hom).skyscraperSheafAdjunction (A := Mod)
    apply (adj.homEquiv P ((G s.val).obj F)).symm.injective
    exact ((zero_moduleStalk_iff Λ s.val P).mpr (vanish s.val s.property)).eq_of_src _ _

end DimensionGrowth.Fourier

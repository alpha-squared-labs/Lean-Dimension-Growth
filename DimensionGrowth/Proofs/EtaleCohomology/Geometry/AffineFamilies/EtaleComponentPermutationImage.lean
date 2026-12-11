/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationSchemeDirectImage
public import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-! On each integral component over the smooth parameter open the permutation
module is the actual small étale pushforward of the constant rank-one module. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite étale integral cover of an affine PID admits one finite sheet
enumeration on a surjective étale covering object. -/
theorem finiteEtalePIDCoverSheets (A : CommRingCat.{0}) [IsDomain A] [IsPrincipalIdealRing A]
    (V : (Spec A).Etale) [IsFinite V.hom] [IsIntegral V.left] :
    ∃ (n : ℕ) (T : (Spec A).Etale) (_ : Function.Surjective T.hom)
      (sheet : Fin n → (T ⟶ V)), enumeratesCoverSheets V sheet := by
  let g : V.left ⟶ Spec A := V.hom
  have : Etale g := V.prop
  have : IsFinite g := inferInstanceAs (IsFinite V.hom)
  have : IsDominant g := g.isDominant_of_isOpenMap g.isOpenMap
  have : IsAffine V.left := isAffine_of_isAffineHom g
  let B := Γ(V.left,⊤)
  let f := (Scheme.ΓSpecIso A).inv ≫ g.appTop
  let : Algebra A B := f.hom.toAlgebra
  obtain ⟨fin,free⟩ := finiteDominantPID_sections g
  have : Module.Finite A B := fin
  have : Module.Free A B := free
  have w : V.left.isoSpec.hom ≫ Spec.map f = g := by
    dsimp only [f]
    rw [Spec.map_comp,Scheme.isoSpec_hom_naturality_assoc,Scheme.isoSpec_Spec_hom]
    simp
  have hf : Spec.map f = V.left.isoSpec.inv ≫ g := (V.left.isoSpec.eq_inv_comp).mpr w
  have et : Etale (Spec.map f) := hf.symm ▸ (inferInstanceAs (Etale (V.left.isoSpec.inv ≫ g)))
  have alg : Algebra.Etale A B := RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp et)
  let e : V ≅ AffineEtaleStalk.siteObject A B alg := MorphismProperty.Over.isoMk V.left.isoSpec w
  obtain ⟨T,_,surj,sheet,enum⟩ := finiteEtaleBasisSheets alg (Module.finBasis A B)
  refine ⟨_,T,surj,fun i ↦ sheet i ≫ e.inv,fun x t ↦ ?_⟩
  let Φ := Scheme.pointSmallEtale (geometricPoint x)
  exact (show (fun i ↦ Φ.fiber.map (sheet i ≫ e.inv) t) = fun i ↦ Φ.fiber.map e.inv (Φ.fiber.map (sheet i) t) from
    funext fun i ↦ Φ.fiber.map_comp_apply _ _ _).symm ▸ ((Φ.fiber.mapIso e.symm).toEquiv.bijective.comp (enum x t))

/-- A single enumeration shared by a cover's permutation isomorphism and its trace. -/
structure CoverSheetEnumeration {S : Scheme.{0}} (V : S.Etale) where
  n : ℕ
  T : S.Etale
  surj : Function.Surjective T.hom
  sheet : Fin n → (T ⟶ V)
  enum : enumeratesCoverSheets V sheet

/-- Package the geometric enumeration once, before specializing the base and its cover. -/
def IntegralEtaleComponentFamily.pidSheetEnumeration (A : CommRingCat.{0}) [IsDomain A] [IsPrincipalIdealRing A]
    (V : (Spec A).Etale) (F : IntegralEtaleComponentFamily V.hom) (i : F.ι) :
    CoverSheetEnumeration (S := Spec A) (F.sitePiece V i) := by
  have : IsIntegral (F.sitePiece V i).left := F.integral i
  have : IsFinite (F.sitePiece V i).hom := F.isFinite i
  apply Classical.choice
  obtain ⟨n,T,surj,sheet,enum⟩ := finiteEtalePIDCoverSheets A (F.sitePiece V i)
  exact ⟨⟨n,T,surj,sheet,enum⟩⟩

namespace CoverSheetEnumeration
variable {S : Scheme.{0}} {V : S.Etale} [IsFinite V.hom] (E : CoverSheetEnumeration V)

abbrev permutationIso := permutationSchemeDirectImageIso V (ZMod 2) E.surj E.sheet E.enum

abbrev schemeTrace := schemeDirectImageModuleTrace V (ZMod 2) E.surj E.sheet E.enum

abbrev TraceCompatibility : Prop :=
  E.permutationIso.hom ≫ E.schemeTrace =
    weightedCoverTransfer V E.sheet E.surj E.enum (𝟙 ((constantModTwoModule S).over V))

theorem trace_compatibility : E.TraceCompatibility :=
  permutationSchemeDirectImageIso_trace V (ZMod 2) E.surj E.sheet E.enum

end CoverSheetEnumeration

namespace IntegralEtaleComponentFamily
variable {S : Scheme.{0}} (V : S.Etale) (F : IntegralEtaleComponentFamily V.hom)
  (sheets : ∀ i : F.ι, CoverSheetEnumeration (F.sitePiece V i)) (i : F.ι)

include sheets in
theorem sheetsExist : Nonempty (CoverSheetEnumeration (F.sitePiece V i)) := ⟨sheets i⟩

abbrev componentPermutationIso :=
  @CoverSheetEnumeration.permutationIso S (F.sitePiece V i) (F.isFinite i) (sheets i)

abbrev componentSchemeTrace :=
  @CoverSheetEnumeration.schemeTrace S (F.sitePiece V i) (sheets i)

theorem componentTraceCompatibility :
    @CoverSheetEnumeration.TraceCompatibility S (F.sitePiece V i) (F.isFinite i) (sheets i) :=
  @CoverSheetEnumeration.trace_compatibility S (F.sitePiece V i) (F.isFinite i) (sheets i)

end IntegralEtaleComponentFamily

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "V" => modTwoProductCover (inc m) (inc d) (inc e) k
local notation "F" => modTwoProductCurveComponents m d e
local notation "A" => Ring (inc m) (inc d) (inc e)
local notation "U" => Spec (CommRingCat.of A)
local instance : IsDomain A := Localization.Away.isDomain (discriminant_ne_zero _ _ _)

/-- The components as objects of the discriminant open's small étale site. -/
abbrev modTwoProductComponentEtale := @IntegralEtaleComponentFamily.sitePiece U V F

/-- Numbered geometric sheets of each individual open component. -/
def modTwoProductComponent_sheetEnumeration :=
  @IntegralEtaleComponentFamily.pidSheetEnumeration (.of A) (inferInstanceAs (IsDomain A))
    (inferInstanceAs (IsPrincipalIdealRing A)) V F

local notation "E" => modTwoProductComponent_sheetEnumeration m d e

abbrev modTwoProductComponent_sheets := @IntegralEtaleComponentFamily.sheetsExist U V F E

/-- On each actual open cover component, the permutation module is the scheme
direct image of the constant module that occurs in compact Shapiro. -/
abbrev modTwoProductComponent_permutationDirectImage :=
  @IntegralEtaleComponentFamily.componentPermutationIso U V F E

/-- The transfer of the same enumerated component, on its actual pushforward of constants. -/
abbrev modTwoProductComponent_schemeTrace :=
  @IntegralEtaleComponentFamily.componentSchemeTrace U V F E

abbrev modTwoProductComponent_permutationDirectImage_trace :=
  @IntegralEtaleComponentFamily.componentTraceCompatibility U V F E

end DimensionGrowth.FixedSquareEllipticOpen

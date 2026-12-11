/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveOddCharacterCover
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationCoverEuler
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveRepresentationCoindTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LissePermutationDirectImage
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafConstant
import all StacksFrontier.AlgebraicGeometry.ContinuousCohomology.FiniteTypeCoinduction
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalSectionsClosed.InverseImage
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTrivialization

/-! The small coefficient direct image of a connected finite étale cover represents
the functions on its geometric sheets with the inverse permutation action. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
attribute [local instance] compactSpace_etaleFundamentalGroup

variable {U : Scheme.{0}} [ConnectedSpace U] (Y : FiniteEtaleOver U) [ConnectedSpace Y.left]
    (S : Type) [Field S] [Finite S]
local notation "site" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "baseX" => (site).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "sheafAt" x:arg => representationSheaf (site) (baseX) x S
local notation "SL" => ModuleCat.uliftFunctor.{1,0} S
local notation "unitS" => ModuleCat.of S S
local notation "V" => (finiteEtaleToEtale U).obj Y
local notation "const₀" => (constantSheaf U.smallEtaleTopology (ModuleCat.{0} S)).obj (unitS)
local notation "perm₀" => (coverDirectImage (ModuleCat.{0} S) (V)).obj ((const₀).over (V))
local notation "sheets" x:arg => (finiteEtaleFiberFunctor x).obj Y
local notation "π₁" x:arg => EtaleFundamentalGroup U x
private def representedOnSheet (v : GeometricPoint Y.left)
    (M : FiniteTypeContinuousModule.{0,1,1} S (π₁ (v.map Y.hom)))
    (e : M.obj.obj.obj.V ≃ₗ[S] (sheets (v.map Y.hom) → S))
    (he : ∀ (g : π₁ (v.map Y.hom)) a t, e ((M.obj.obj.obj.ρ g).asHom.hom a) t = e a (g⁻¹ • t)) :
    (sheafAt (v.map Y.hom)).obj M ≅ liftedResidualSystem (perm₀) := by
  have : IsFinite Y.hom := Y.prop.1
  have : Etale Y.hom := Y.prop.2
  have : ConnectedSpace ((𝟭 Scheme).obj Y.left) := inferInstanceAs (ConnectedSpace Y.left)
  have : ConnectedSpace ((Functor.fromPUnit U).obj Y.right) := inferInstanceAs (ConnectedSpace U)
  let x := v.map Y.hom
  let t : sheets x := finiteEtaleOverSourcePoint Y.prop v
  let Yb : (site).Scheme := ⟨Y.left,contains_of_locallyOfFiniteType_of_quasiCompact (site) Y.hom (baseX).property⟩
  let φ : Yb ⟶ (baseX) := ObjectProperty.homMk Y.hom
  have : IsFinite φ.hom := Y.prop.1
  have : Etale φ.hom := Y.prop.2
  let G := π₁ x
  let H : OpenSubgroup G := ⟨MulAction.stabilizer G t,
    EtaleFundamentalGroup.isOpen_coe_of_isOpenSubgroup ⟨Y,t,rfl⟩⟩
  have range : (etaleFundamentalGroupMap φ.hom v).toMonoidHom.range = H.toSubgroup :=
    range_etaleFundamentalGroupMap_eq_stabilizer Y.prop v
  have trans : ∀ y : sheets x, ∃ g : G, g • t = y := exists_smul_eq_of_connectedSpace_left Y t
  let read : G ⧸ H.toSubgroup ≃ sheets x :=
    Equiv.ofBijective (MulAction.ofQuotientStabilizer G t)
      ⟨MulAction.injective_ofQuotientStabilizer G t,fun y ↦ by
        obtain ⟨g,rfl⟩ := trans y
        exact ⟨QuotientGroup.mk g,rfl⟩⟩
  let E : ObjectProperty.FullSubcategory (ModuleCat.isFG.{1} S) :=
    ⟨(SL).obj (unitS),show Module.Finite S (ULift.{1} S) from Module.Finite.equiv ULift.moduleEquiv.symm⟩
  let T := (finiteTypeContinuousModuleTrivial S G).obj E
  let C := (finiteTypeContinuousModuleCoind S H).obj T
  let u : M.obj.obj.obj.V ≃ₗ[S] C.obj.obj.obj.V :=
    (e.trans (LinearEquiv.piCongrLeft' S (fun _ ↦ S) read.symm)).trans
      (LinearEquiv.piCongrRight fun _ ↦ ULift.moduleEquiv.symm)
  have inter (g:G) (b:M.obj.obj.obj.V) :
      u ((M.obj.obj.obj.ρ g).asHom.hom b) = (C.obj.obj.obj.ρ g).asHom.hom (u b) := by
    funext q
    apply ULift.ext
    change e ((M.obj.obj.obj.ρ g).asHom.hom b) (read q) = e b (read (g⁻¹ • q))
    rw [he]
    exact congrArg (e b) (MulAction.ofQuotientStabilizer_smul G t g⁻¹ q).symm
  let f : M ⟶ C := ObjectProperty.homMk ((homEquiv S G M.obj C.obj).symm ⟨u.toLinearMap,inter⟩)
  have : IsIso f := isIso_of_bijective S G f u.bijective
  let up := sheafCompose U.smallEtaleTopology (SL)
  have : Y.left.smallEtaleTopology.PreservesSheafification (SL) :=
    EtaleSiteComparison.smallEtaleModuleLiftPreservesSheafification S Y.left
  let c : (ModuleCat.uliftFunctor.{0,1} S).obj E.obj ≅ (SL).obj (unitS) :=
    (ULift.moduleEquiv (R:=S) (M:=E.obj)).toModuleIso
  let ct := constantSheaf Y.left.smallEtaleTopology (ModuleCat.{1} S)
  let push := Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} S Y.hom
  let iy := (representationSheafCoindTrivialIso (site) φ S v H (fun g ↦ range.le ⟨g,rfl⟩)
    (fun _ h ↦ range.ge h)).app E
  let cst := (constantCommuteCompose Y.left.smallEtaleTopology (SL)).app (unitS)
  exact (sheafAt x).mapIso (asIso f) ≪≫ iy ≪≫ push.mapIso (ct.mapIso c ≪≫ cst.symm) ≪≫
    up.mapIso (geometricConstantDirectImageIso (V) S).symm

/-- Identify a given continuous module with the actual direct image on the small
site from its linear equivariant identification with the functions on the fibre. -/
def representedPermutationSheafIso (x : GeometricPoint U) (t : sheets x)
    (M : FiniteTypeContinuousModule.{0,1,1} S (π₁ x))
    (e : M.obj.obj.obj.V ≃ₗ[S] (sheets x → S))
    (he : ∀ (g : π₁ x) a z, e ((M.obj.obj.obj.ρ g).asHom.hom a) z = e a (g⁻¹ • z)) :
    (sheafAt x).obj M ≅ liftedResidualSystem (perm₀) := by
  let v : GeometricPoint Y.left := ⟨x.residueField,t.val⟩
  have ht : v.map Y.hom = x := by change ⟨x.residueField,t.val ≫ Y.hom⟩ = x; rw [t.property]
  have aux (x' : GeometricPoint U) (h : v.map Y.hom = x')
      (M' : FiniteTypeContinuousModule.{0,1,1} S (π₁ x'))
      (e' : M'.obj.obj.obj.V ≃ₗ[S] (sheets x' → S))
      (he' : ∀ (g : π₁ x') a z, e' ((M'.obj.obj.obj.ρ g).asHom.hom a) z = e' a (g⁻¹ • z)) :
      (sheafAt x').obj M' ≅ liftedResidualSystem (perm₀) := by
    subst x'
    exact representedOnSheet Y S v M' e' he'
  exact aux x ht M e he

end DimensionGrowth.Fourier

/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticFrobenius

/-! Degree zero for the compact arithmetic coefficient tower on the
geometric projective line. An interior restriction is computed by the
commuting square of inverse images. A vanishing boundary germ supplies
an étale neighbourhood intersecting the irreducible interior. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
variable {X Y U V : Scheme.{0}} {R : Type} [CommRing R]

/-- Restriction to the inverse-image open, without changing the ambient
coefficient sheaf to a different extension by zero. -/
def pulledExtensionRestriction (j : U ⟶ X) (i : V ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion i]
    (f : Y ⟶ X) (v : V ⟶ U) (w : i ≫ f = v ≫ j) (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} R)) :
    ((openSite i).sheafPushforwardContinuous (ModuleCat.{0} R) _ _).obj
      ((arithmeticPullback f (ModuleCat.{0} R)).obj ((extensionByZero j R).obj F)) ≅
      (arithmeticPullback v (ModuleCat.{0} R)).obj F :=
  (arithmeticPullbackOpenRestriction (ModuleCat.{0} R) i).symm.app _ ≪≫
    (arithmeticPullbackSquare (ModuleCat.{0} R) f j i v w).app _ ≪≫
    (arithmeticPullback v (ModuleCat.{0} R)).mapIso
      ((arithmeticPullbackOpenRestriction (ModuleCat.{0} R) j).app _ ≪≫ (restrictionIso j F).symm)

/-- A module sheaf with lisse restriction to a preirreducible open and zero
boundary stalks has zero global sections if the open meets its boundary in closure. -/
theorem globalSections_of_zeroBoundary (j : U ⟶ X) [IsOpenImmersion j] [PreirreducibleSpace U]
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (boundary : ∃ x ∈ closure (Set.range j), x ∉ Set.range j)
    (outside : ∀ x : X, x ∉ Set.range j → IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj G))
    {P : ObjectProperty (ModuleCat.{0} R)}
    (lisse : (((openSite j).sheafPushforwardContinuous (ModuleCat.{0} R) _ _).obj G).IsLocallyConstantIn
      U.smallEtaleTopology P) :
    IsZero (G.obj.obj (op (baseObject X))) := by
  let D := openSite j
  let T := D.obj (baseObject U)
  let H := (D.sheafPushforwardContinuous (ModuleCat.{0} R) U.smallEtaleTopology X.smallEtaleTopology).obj G
  have hj : T.hom = j := Category.id_comp j
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro s
  obtain ⟨x,hcl,hx⟩ := boundary
  obtain ⟨W,w,hw,hzero⟩ := exists_zero_neighbourhood G (geometricPoint x) (outside x hx) s
  have hxW : x ∈ Set.range W.hom := ⟨w,hw.trans (geometricPoint_image x)⟩
  obtain ⟨_,hy,y,rfl⟩ := mem_closure_iff.mp hcl (Set.range W.hom) W.hom.isOpenMap.isOpen_range hxW
  let Z : U.Etale := Scheme.Etale.mk (pullback.snd W.hom j)
  let a : D.obj Z ⟶ W := MorphismProperty.Over.homMk (pullback.fst W.hom j) pullback.condition
  have zy : y ∈ Set.range (pullback.snd W.hom j) := by rw [Scheme.Pullback.range_snd]; exact hy
  have : Nonempty Z.left := ⟨zy.choose⟩
  let t : H.obj.obj (op (baseObject U)) := G.obj.map (toBase T).op s
  have tz : H.obj.map (toBase Z).op t = 0 := by
    change G.obj.map (D.map (toBase Z)).op (G.obj.map (toBase T).op s) = 0
    rw [restrict_global G,← restrict_global G a,hzero,map_zero]
  have ht := restrict_eq_zero_of_neighbourhood H (baseObject U) ((H.isLocallyConstantIn_iff P).mp lisse _)
    t tz
  have id : toBase (baseObject U) = 𝟙 _ := (eq_toBase _).symm
  have tid : H.obj.map (toBase (baseObject U)).op = 𝟙 _ :=
    (congrArg (fun a : baseObject U ⟶ baseObject U ↦ H.obj.map a.op) id).trans (H.obj.map_id _)
  have tzero : t = 0 := (ConcreteCategory.congr_hom tid t).symm.trans ht
  exact eq_zero_of_restrict_of_boundary G T s tzero (fun z hz ↦ outside z (hj ▸ hz))

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local notation "D" => fixedSquareDiscriminant m d e
local notation "Dg" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "C" => parameterCompactification k D
local notation "Cg" => parameterCompactification κ Dg
local notation "π" => pencilLineProjection k
local notation "πU" => pencilOpenProjection m d e
set_option quotPrecheck false in
local notation "L" n:arg => ModuleCat.{0} (Level k n)
local notation "E" n:arg => torsionTwistedDual m d e n k
set_option quotPrecheck false in
local notation "G" n:arg => (extensionByZero (C).j (Level k n)).obj (E n)

theorem pulledCompactAbelian_degreeZero (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (pulledCompactAbelian m d e n) 0) := by
  have : NeZero (2 : κ) := ⟨fun h ↦ NeZero.ne (2:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
  have : NeZero (3 : κ) := ⟨fun h ↦ NeZero.ne (3:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
  have deg : (Dg).natDegree ≠ 0 := by rw [fixedSquareDiscriminant_degree]; decide
  have : IsDomain (Localization.Away Dg) := Localization.Away.isDomain (fun h ↦ deg (h ▸ Polynomial.natDegree_zero))
  have : PreirreducibleSpace (parameterOpen Dg) :=
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum (Localization.Away Dg)))
  have lisse := arithmeticPullback_locallyConstant (L n) πU (E n) (torsionTwistedDual_rankTwo m d e n k)
  let eR := pulledExtensionRestriction (C).j (Cg).j π πU (pencilProjection_chart m d e).symm (E n)
  have sec := globalSections_of_zeroBoundary (Cg).j (pulledCompactCoefficient m d e n)
    (exists_boundary_specialization (Cg) (parameterStructure_not_proper Dg deg))
    (fun x hx ↦ pulledCompactCoefficient_boundary m d e n (geometricPoint x) (by rwa [geometricPoint_image]))
    (lisse.of_iso eR.symm)
  have hz := degreeZero_of_globalSections_isZero (pulledCompactCoefficient m d e n) sec
  let ab := (arithmeticPullbackForget (R := Level k n) π).app (G n)
  let h := (Sheaf.functorH.{0} _ 0).mapIso ab
  exact ⟨fun a b ↦ ((ConcreteCategory.isIso_iff_bijective h.hom).mp inferInstance).injective (hz.elim (h.hom a) (h.hom b))⟩

theorem arithmeticCompactLevel_zero (n : ℕ) : IsZero (arithmeticCompactLevel m d e n 0) :=
  ModuleCat.isZero_iff_subsingleton.mpr (pulledCompactAbelian_degreeZero m d e n)

theorem arithmeticCompactIntegral_zero : IsZero (limit (arithmeticCompactDiagram m d e 0)) :=
  (limit.isLimit _).isZero_pt ((arithmeticCompactDiagram m d e 0).isZero_iff.mpr
    (fun n ↦ arithmeticCompactLevel_zero m d e n.unop))

theorem arithmeticCompactGroup_zero (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    IsZero (arithmeticCompactGroup m d e ι ψ 0) :=
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).map_isZero (arithmeticCompactIntegral_zero m d e)

end DimensionGrowth.FixedSquareEllipticOpen

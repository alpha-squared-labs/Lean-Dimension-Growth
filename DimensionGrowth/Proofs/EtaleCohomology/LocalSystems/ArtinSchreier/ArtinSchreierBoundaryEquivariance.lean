/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierOpenEquations

/-! Pullback on binary compact cohomology of a punctured projective line.
The finite boundary germs are permuted by the underlying scheme map, including
when the map acts on the ground field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{0}
local notation "Cℤ" => AddCommGrpCat.of (ULift.{0} ℤ)
local notation "η" X:arg => toSheafify (Scheme.smallEtaleTopology X) ((Functor.const (Scheme.Etale X)ᵒᵖ).obj Cℤ)
local notation "M" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "loc" j:arg => compactConstantLocalization j M

private theorem eval_zero {X : Scheme.{0}} (F : Sheaf X.smallEtaleTopology Ab) (z : Sheaf.H.{0} F 0) :
    Sheaf.H.equiv₀ F (sectionTerminal X) z = (Abelian.Ext.addEquiv₀ z).hom.app (op (baseObject X)) ((η X).app _ (ULift.up 1)) := rfl

/-- Degree-zero pullback restricts the section on the terminal étale object. -/
theorem isoRestrictionH0_section {X Y : Scheme.{0}} (a : X ≅ Y) (F : Sheaf Y.smallEtaleTopology Ab)
    (z : Sheaf.H.{0} F 0) :
    Sheaf.H.equiv₀ _ (sectionTerminal X) (Sheaf.H.pullback (isoRestriction a Ab) (isoRestrictionConstant a Ab Cℤ) F 0 z) =
    F.obj.map (toBase ((openSite a.hom).obj (baseObject X))).op (Sheaf.H.equiv₀ F (sectionTerminal Y) z) := by
  let T := baseObject X
  let U := (openSite a.hom).obj T
  let g := Abelian.Ext.addEquiv₀ z
  let c := (isoRestrictionConstant a Ab Cℤ).hom
  have const : c.app (op T) ((η X).app _ (ULift.up 1)) = (η Y).app (op U) (ULift.up 1) :=
    ConcreteCategory.congr_hom (congr_app (toSheafify_sheafifyLift X.smallEtaleTopology
      (Functor.whiskerLeft (openSite a.hom).op (η Y)) _) (op T)) (ULift.up 1)
  rw [eval_zero,Sheaf.H.addEquiv₀_pullback,eval_zero]
  change g.hom.app (op U) (c.app (op T) ((η X).app (op T) (ULift.up 1))) =
    F.obj.map (toBase U).op (g.hom.app _ ((η Y).app _ (ULift.up 1)))
  rw [const,← g.hom.naturality_apply]
  exact congrArg (g.hom.app (op U)) ((η Y).naturality_apply (toBase U).op (ULift.up 1))

/-- Vanishing of a global section germ depends only on the underlying point. -/
theorem globalEtaleGerm_zero_of_same_point {X : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω]
    [Field Ω'] [IsSepClosed Ω'] (p : Spec (.of Ω) ⟶ X) (t : Spec (.of Ω') ⟶ X) (h : p default = t default)
    (F : Sheaf X.smallEtaleTopology Ab) (z : Sheaf.H.{0} F 0) (zero : globalEtaleGerm p F z = 0) :
    globalEtaleGerm t F z = 0 := by
  let P := Scheme.pointSmallEtale p
  let T := Scheme.pointSmallEtale t
  let B := baseObject X
  let b : P.fiber.obj B := Over.homMk p (Category.comp_id _)
  let c : T.fiber.obj B := Over.homMk t (Category.comp_id _)
  let s := Sheaf.H.equiv₀ F (sectionTerminal X) z
  have van : P.toPresheafFiber B b F.obj s = P.toPresheafFiber B b F.obj 0 := zero.trans (map_zero _).symm
  obtain ⟨V,f,v,_,hz⟩ := (P.toPresheafFiber_eq_iff' B b s 0).mp van
  obtain ⟨w,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective t rfl V (Scheme.pointSmallEtaleFiberObjToPreimage p h v)
  have mapw : T.fiber.map f w = c := Over.OverMorphism.ext (by
    change (T.fiber.map f w).left = t
    exact (Category.comp_id _).symm.trans (Over.w _))
  exact ((T.toPresheafFiber_eq_iff' B c s 0).mpr ⟨V,f,w,mapw,hz⟩).trans (map_zero _)

/-- Pulling back a global section transports the vanishing of its germs. -/
theorem isoRestriction_germ_zero_iff {X Y : Scheme.{0}} (a : X ≅ Y) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (F : Sheaf Y.smallEtaleTopology Ab) (z : Sheaf.H.{0} F 0) :
    globalEtaleGerm s ((isoRestriction a Ab).obj F) (Sheaf.H.pullback (isoRestriction a Ab)
      (isoRestrictionConstant a Ab Cℤ) F 0 z) = 0 ↔ globalEtaleGerm (s ≫ a.hom) F z = 0 := by
  let Φ := Scheme.pointSmallEtale s
  let e := ((arithmeticPullbackStalk a.hom Ab s).app F).symm ≪≫
    Φ.sheafFiber.mapIso ((arithmeticPullbackOpenRestriction Ab a.hom).app F)
  let x := globalEtaleGerm (s ≫ a.hom) F z
  have eq : e.hom x = globalEtaleGerm s ((isoRestriction a Ab).obj F)
      (Sheaf.H.pullback (isoRestriction a Ab) (isoRestrictionConstant a Ab Cℤ) F 0 z) := by
    change e.hom x = Φ.toPresheafFiber (baseObject X) (Over.homMk s (Category.comp_id _))
      ((isoRestriction a Ab).obj F).obj (Sheaf.H.equiv₀ _ (sectionTerminal X) _)
    rw [isoRestrictionH0_section]
    exact cartierOpenRestriction_baseGerm a.hom s F (Sheaf.H.equiv₀ F (sectionTerminal Y) z)
  rw [← eq]
  exact e.addCommGroupIsoToAddEquiv.map_eq_zero_iff

/-- Any geometric lift of a marked point detects zero in its boundary coordinate. -/
theorem compactBoundaryCoordinates_zero_iff {X U : Scheme.{0}} {Ω I : Type} [Field Ω] [IsAlgClosed Ω] [Finite I]
    (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of Ω)) [LocallyOfFiniteType f]
    (idx : I ≃ {x : X // x ∉ Set.range j}) (i : I) {L : Type} [Field L] [IsSepClosed L]
    (t : Spec (.of L) ⟶ X) (ht : t default = (idx i).val) (z : Sheaf.H.{0} (loc j).X₃ 0) :
    compactBoundaryCoordinates j f idx z i = 0 ↔ globalEtaleGerm t (loc j).X₃ z = 0 := by
  classical
  let Z : Set X := (Set.range j)ᶜ
  have closed : IsClosed Z := j.isOpenEmbedding.isOpen_range.isClosed_compl
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : JacobsonSpace Z := JacobsonSpace.of_isClosedEmbedding closed.isClosedEmbedding_subtypeVal
  have : Finite Z := Finite.of_equiv _ idx
  have pc : IsClosed {(idx i).val} := by
    simpa only [Set.image_singleton] using closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton (x := (idx i : Z)))
  let p := pointOfClosedPoint f (idx i).val pc
  have hp : p default = (idx i).val := pointOfClosedPoint_apply ..
  have outside : p default ∉ Set.range j := hp.symm ▸ (idx i).property
  change boundaryStalkScalar j p outside (globalEtaleGerm p (loc j).X₃ z) = 0 ↔ _
  rw [(boundaryStalkScalar j p outside).map_eq_zero_iff]
  exact ⟨globalEtaleGerm_zero_of_same_point p t (hp.trans ht.symm) _ _,
    globalEtaleGerm_zero_of_same_point t p (ht.trans hp.symm) _ _⟩

/-- An isomorphism on the middle terms preserves both localization subobjects
when the forward and backward composites to their quotients vanish. -/
def localizationIsoOfCrossZero {C : Type*} [Category* C] [Abelian C] {S T : ShortComplex C}
    (hs : S.ShortExact) (ht : T.ShortExact) (e : S.X₂ ≅ T.X₂)
    (forward : S.f ≫ e.hom ≫ T.g = 0) (back : T.f ≫ e.inv ≫ S.g = 0) : S ≅ T := by
  have := hs.mono_f
  have := ht.mono_f
  have := hs.epi_g
  have := ht.epi_g
  let compare {P Q : ShortComplex C} (hP : P.ShortExact) (hQ : Q.ShortExact)
      (e : P.X₂ ⟶ Q.X₂) (van : P.f ≫ e ≫ Q.g = 0) : P ⟶ Q := by
    have := hP.epi_g
    have := hQ.mono_f
    let cross : (P.f ≫ e) ≫ Q.g = 0 := (Category.assoc ..).trans van
    exact ⟨hQ.exact.lift _ cross,e,hP.exact.desc _ van,hQ.exact.lift_f _ cross,(hP.exact.g_desc _ van).symm⟩
  let a := compare hs ht e.hom forward
  let b := compare ht hs e.inv back
  have inv {P Q : ShortComplex C} (f : P ⟶ Q) (g : Q ⟶ P) [Mono P.f] [Epi P.g]
      (mid : f.τ₂ ≫ g.τ₂ = 𝟙 _) : f ≫ g = 𝟙 _ := by
    ext
    · apply (cancel_mono P.f).mp
      change (f.τ₁ ≫ g.τ₁) ≫ P.f = 𝟙 P.X₁ ≫ P.f
      rw [Category.assoc,g.comm₁₂,← Category.assoc,f.comm₁₂,Category.assoc,mid,Category.comp_id,Category.id_comp]
    · exact mid
    · apply (cancel_epi P.g).mp
      change P.g ≫ f.τ₃ ≫ g.τ₃ = P.g ≫ 𝟙 P.X₃
      rw [← Category.assoc,← f.comm₂₃,Category.assoc,← g.comm₂₃,← Category.assoc,mid,Category.id_comp,Category.comp_id]
  exact ⟨a,b,inv a b e.hom_inv_id,inv b a e.inv_hom_id⟩

/-- Pullback of the constant localization sequence under an automorphism
preserving the open. -/
def compactConstantLocalizationAutomorphism {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (a : X ≅ X) (pres : ∀ x, x ∈ Set.range j ↔ a.hom x ∈ Set.range j) :
    (loc j).map (isoRestriction a Ab) ≅ loc j := by
  let P := isoRestriction a Ab
  let S := (loc j).map P
  let L := loc j
  let h := compactConstantLocalization_shortExact j M
  let e := ((arithmeticPullbackOpenRestriction Ab a.hom).app L.X₂).symm ≪≫
    arithmeticPullbackConstant Ab a.hom (AddCommGrpCat.of (ZMod 2))
  apply localizationIsoOfCrossZero (h.map_of_exact P) h e
  all_goals
    apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyFaithful Ab).map_injective
    rintro ⟨_,⟨x⟩⟩
    let s := geometricPoint x
    let Φ := Scheme.pointSmallEtale s
    let Ψ := Scheme.pointSmallEtale (s ≫ a.hom)
    let stalk (F : Sheaf X.smallEtaleTopology Ab) :=
      Φ.sheafFiber.mapIso ((arithmeticPullbackOpenRestriction Ab a.hom).app F).symm ≪≫
        (arithmeticPullbackStalk a.hom Ab s).app F
    have transported : s default ∈ Set.range j ↔ (s ≫ a.hom) default ∈ Set.range j := pres _
  · by_cases inside : s default ∈ Set.range j
    · exact (compactConstantLocalization_zero_on_open j s M inside).eq_of_tgt _ _
    · have z := (h.map_of_exact Ψ.sheafFiber).isIso_g_iff.mp
        (boundaryMapStalkIso j (s ≫ a.hom) (fun hx ↦ inside (transported.mpr hx)))
      exact (z.of_iso (stalk L.X₁)).eq_of_src _ _
  · by_cases inside : s default ∈ Set.range j
    · have z := compactConstantLocalization_zero_on_open j (s ≫ a.hom) M (transported.mp inside)
      exact (z.of_iso (stalk L.X₃)).eq_of_tgt _ _
    · have z := (h.map_of_exact Φ.sheafFiber).isIso_g_iff.mp (boundaryMapStalkIso j s inside)
      exact z.eq_of_src _ _

namespace ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)]
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local instance (priority := 3000) : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType

/-- Every localization comparison inducing an isomorphism on the quotient
permutes the binary germ values by the actual scheme map. -/
theorem projectiveLine_compactFirst_equivariant {U : Scheme.{0}} {I : Type} [Finite I]
    (j : U ⟶ P) [IsOpenImmersion j] (idx : Option I ≃ {x : P // x ∉ Set.range j})
    (a : P ≅ P) (τ : Equiv.Perm I) (points : ∀ i, a.hom (idx i).val = (idx (τ.optionCongr i)).val)
    (φ : (loc j).map (isoRestriction a Ab) ⟶ loc j) [IsIso φ.τ₃]
    (x : compactCohomology j (constantModTwoModule U) 1) (i : I) :
    projectiveLine_compactFirst_coordinates K j idx (Sheaf.H.map φ.τ₁ 1
      (Sheaf.H.pullback (isoRestriction a Ab) (isoRestrictionConstant a Ab Cℤ) _ 1 x)) i =
      projectiveLine_compactFirst_coordinates K j idx x (τ i) := by
  apply projectiveLine_compactFirst_equivariant_of_germs K j idx a τ φ _ x i
  intro z r
  let s := geometricPoint (idx r).val
  have hs : s default = (idx r).val := geometricPoint_image _
  have ht : (s ≫ a.hom) default = (idx (τ.optionCongr r)).val :=
    (congrArg a.hom hs).trans (points r)
  apply (show ∀ u v : ZMod 2, (u = 0 ↔ v = 0) → u = v by decide)
  rw [compactBoundaryCoordinates_zero_iff j (lineBase K) idx r s hs,
    compactBoundaryCoordinates_zero_iff j (lineBase K) idx _ (s ≫ a.hom) ht,globalEtaleGerm_natural]
  let e := asIso ((Scheme.pointSmallEtale s).sheafFiber.map φ.τ₃)
  exact e.addCommGroupIsoToAddEquiv.map_eq_zero_iff.trans (isoRestriction_germ_zero_iff a s (loc j).X₃ z)

/-- The geometric pullback uses the canonical constant coefficient isomorphism
and the induced map on the kernel of restriction to the boundary. -/
def binaryCompactFirstPullback {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (a : X ≅ X)
    (pres : ∀ x, x ∈ Set.range j ↔ a.hom x ∈ Set.range j) :
    AddMonoid.End (compactCohomology j (constantModTwoModule U) 1) :=
  let φ := (compactConstantLocalizationAutomorphism j a pres).hom
  (Sheaf.H.map φ.τ₁ 1).comp (Sheaf.H.pullback (isoRestriction a Ab) (isoRestrictionConstant a Ab Cℤ) _ 1)

/-- An automorphism permuting the marked boundary preserves the open. -/
theorem openPreservedByBoundary {X U : Scheme.{0}} {I : Type} (j : U ⟶ X)
    (idx : I ≃ {x : X // x ∉ Set.range j}) (a : X ≅ X) (τ : Equiv.Perm I)
    (points : ∀ i, a.hom (idx i).val = (idx (τ i)).val) (x : X) :
    x ∈ Set.range j ↔ a.hom x ∈ Set.range j := by
  apply not_iff_not.mp
  constructor
  · intro h
    obtain ⟨i,hi⟩ := idx.surjective ⟨x,h⟩
    rw [← show (idx i).val = x from congrArg Subtype.val hi,points]
    exact (idx (τ i)).property
  · intro h
    obtain ⟨i,hi⟩ := idx.surjective ⟨a.hom x,h⟩
    have eq : a.hom (idx (τ.symm i)).val = a.hom x := by
      rw [points,τ.apply_symm_apply,hi]
    exact (Scheme.homeoOfIso a).injective eq ▸ (idx (τ.symm i)).property

/-- In the geometric boundary coordinates the actual pullback sends a
function to its composition with the permutation induced on finite punctures. -/
theorem projectiveLine_binaryCompactFirstPullback_coordinates {U : Scheme.{0}} {I : Type} [Finite I]
    (j : U ⟶ P) [IsOpenImmersion j] (idx : Option I ≃ {x : P // x ∉ Set.range j})
    (a : P ≅ P) (τ : Equiv.Perm I) (points : ∀ i, a.hom (idx i).val = (idx (τ.optionCongr i)).val)
    (x : compactCohomology j (constantModTwoModule U) 1) (i : I) :
    projectiveLine_compactFirst_coordinates K j idx
      (binaryCompactFirstPullback j a (openPreservedByBoundary j idx a τ.optionCongr points) x) i =
      projectiveLine_compactFirst_coordinates K j idx x (τ i) := by
  let e := compactConstantLocalizationAutomorphism j a (openPreservedByBoundary j idx a τ.optionCongr points)
  have : IsIso e.hom.τ₃ := inferInstanceAs (IsIso (ShortComplex.π₃.mapIso e).hom)
  exact projectiveLine_compactFirst_equivariant K j idx a τ points e.hom x i

end ParameterProjectiveLine
end DimensionGrowth.EtaleCompactSections

/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzRowDeckExtension
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzRegularRowDeck
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzRowFibreOrbits
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat

/-! The closed graphs of the extended deck transformations cover the fibre
square, since they cover its dense open over the punctured line. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
namespace DimensionGrowth.Katz.RowCoverCompletion
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
open EllipticArtinSchreier DimensionGrowth.Fourier
attribute [local instance] finite curve smooth dominant rank
attribute [local instance 2000] IrreducibleSpace.connectedSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

theorem deck_transitive {K : Type} [Field K] {D : Polynomial K} [IrreducibleSpace (parameterOpen D)]
    (Y : FiniteEtaleOver (parameterOpen D)) [IsGalois Y] [IsIntegral Y.left]
    {r : ℕ} (C : RowCoverCompletion Y.hom r) (x z : C.carrier) (hxz : C.projection x = C.projection z) :
    ∃ t : C.carrier ≅ C.carrier, t.hom ≫ C.projection = C.projection ∧ t.hom x = z := by
  classical
  let p := C.projection
  let i := C.inclusion
  let j := (parameterCompactification K D).j
  let W := pullback p p
  let l := pullback.fst p p
  let h := pullback.snd p p
  let b := l ≫ p
  let openIso (τ : Aut Y) : Y.left ≅ Y.left := ⟨τ.asIso.hom.left,τ.asIso.inv.left,
    congrArg (fun u : Y ⟶ Y ↦ u.left) τ.asIso.hom_inv_id,congrArg (fun u : Y ⟶ Y ↦ u.left) τ.asIso.inv_hom_id⟩
  have : IsIntegral ((𝟭 Scheme).obj Y.left) := ‹IsIntegral Y.left›
  have extension (τ : Aut Y) := C.extendDeck (openIso τ) (MorphismProperty.Over.w τ.asIso.hom)
  choose d ext restr using extension
  let graph (τ : Aut Y) : C.carrier ⟶ W := pullback.lift (𝟙 _) (d τ).hom ((Category.id_comp p).trans (restr τ).symm)
  have fst (τ) : graph τ ≫ l = 𝟙 _ := pullback.lift_fst ..
  have snd (τ) : graph τ ≫ h = (d τ).hom := pullback.lift_snd ..
  have closed : IsClosed (⋃ τ, Set.range (graph τ)) := by
    apply isClosed_iUnion_of_finite
    intro τ
    have : IsClosedImmersion (graph τ ≫ l) := (fst τ) ▸ inferInstanceAs (IsClosedImmersion (𝟙 C.carrier))
    have : IsClosedImmersion (graph τ) := IsClosedImmersion.of_comp (graph τ) l
    exact (graph τ).isClosedEmbedding.isClosed_range
  have onOpen : b ⁻¹' Set.range j ⊆ ⋃ τ, Set.range (graph τ) := by
    intro w hw
    change b w ∈ Set.range j at hw
    let s := W.algClosedPointHom w
    let S := Spec (.of (AlgebraicClosure (W.residueField w)))
    have sw (v : S) : s v = w := W.algClosedPointHom_apply w v
    have range : Set.range (s ≫ b) ⊆ Set.range j := by
      rintro _ ⟨v,rfl⟩
      change b (s v) ∈ Set.range j
      rwa [sw]
    let u := IsOpenImmersion.lift j (s ≫ b) range
    have hu : u ≫ j = s ≫ b := IsOpenImmersion.lift_fac ..
    have comm : l ≫ p = h ≫ p := pullback.condition
    let a := C.square.lift (s ≫ l) u ((Category.assoc ..).trans hu.symm)
    let c := C.square.lift (s ≫ h) u (by rw [Category.assoc,← comm]; exact hu.symm)
    have ai : a ≫ i = s ≫ l := C.square.lift_fst ..
    have ci : c ≫ i = s ≫ h := C.square.lift_fst ..
    let t := (W.algClosedPoint w)
    let pt : GeometricPoint (parameterOpen D) := { t with hom := u }
    let F := finiteEtaleFiberFintypeFunctor _ pt
    let A : F.obj Y := ⟨a,C.square.lift_snd ..⟩
    let B : F.obj Y := ⟨c,C.square.lift_snd ..⟩
    obtain ⟨τ,hτ⟩ := MulAction.exists_smul_eq (Aut Y) A B
    have eq : a ≫ τ.asIso.hom.left = c := congrArg Subtype.val hτ
    have atS : (s ≫ l) ≫ (d τ).hom = s ≫ h := by
      rw [← ai,Category.assoc,ext τ,← Category.assoc,← ci]
      exact congrArg (· ≫ i) eq
    have sg : (s ≫ l) ≫ graph τ = s := by
      apply pullback.hom_ext
      · rw [Category.assoc,fst,Category.comp_id]
      · rw [Category.assoc,snd,atS]
    refine Set.mem_iUnion.mpr ⟨τ,l w,?_⟩
    have atPoint : graph τ (l (s default)) = s default := congrArg (fun v : S ⟶ W ↦ v default) sg
    rwa [sw] at atPoint
  have : IsIntegral (binaryProjectiveLine K) := lineIntegral K
  have : IsIntegral (parameterCompactification K D).Xbar := lineIntegral K
  have : Nonempty (parameterOpen D) := ‹IrreducibleSpace (parameterOpen D)›.toNonempty
  have : IsDominant j := j.isDominant_of_isOpenMap j.isOpenMap
  have free := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree p r
  obtain ⟨_,flat,fp⟩ := (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p).mp free
  have : UniversallyOpen p := UniversallyOpen.of_flat p
  have dense : Dense (⋃ τ, Set.range (graph τ)) := (j.denseRange.preimage b.isOpenMap).mono onOpen
  obtain ⟨w,hw₁,hw₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := p) x z hxz
  have hw : w ∈ ⋃ τ, Set.range (graph τ) := by rw [← closed.closure_eq,dense.closure_eq]; trivial
  obtain ⟨τ,v,hv⟩ := Set.mem_iUnion.mp hw
  have xv : v = x := ((congrArg (fun u : C.carrier ⟶ C.carrier ↦ u v) (fst τ)).symm.trans
    (congrArg l hv)).trans hw₁
  refine ⟨d τ,restr τ,?_⟩
  rw [← xv]
  exact ((congrArg (fun u : C.carrier ⟶ C.carrier ↦ u v) (snd τ)).symm.trans (congrArg h hv)).trans hw₂

/-- The ramification index at every point over a closed point of the line
divides the degree. This holds also above every omitted finite point. -/
theorem index_dvd_degree {K : Type} [Field K] [IsAlgClosed K] {D : Polynomial K}
    [IrreducibleSpace (parameterOpen D)] (Y : FiniteEtaleOver (parameterOpen D))
    [IsGalois Y] [ConnectedSpace Y.left] {r : ℕ} (C : RowCoverCompletion Y.hom r)
    (x : C.carrier) (hy : IsClosed ({C.projection x} : Set (binaryProjectiveLine K))) :
    curveLocalIndex C.projection x ∣ r := by
  have : IsOpenImmersion C.inclusion := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) C.square.flip inferInstance
  have : Nonempty Y.left := ‹ConnectedSpace Y.left›.toNonempty
  have := C.curve
  have : Nonempty ((𝟭 Scheme).obj Y.left) := ‹ConnectedSpace Y.left›.toNonempty
  have : IsIntegral Y.left := isIntegral_of_isOpenImmersion C.inclusion
  have : SmoothOfRelativeDimension 1 (lineBase K) := lineSmooth K
  have : Smooth (lineBase K) := SmoothOfRelativeDimension.smooth 1 _
  have : IsCurve K (lineBase K) := { topologicalKrullDim_eq_one := lineDimension K }
  exact curveLocalIndex_dvd_of_deck (C.projection ≫ lineBase K) (lineBase K) C.projection rfl r x hy
    (deck_transitive Y C x)

end DimensionGrowth.Katz.RowCoverCompletion

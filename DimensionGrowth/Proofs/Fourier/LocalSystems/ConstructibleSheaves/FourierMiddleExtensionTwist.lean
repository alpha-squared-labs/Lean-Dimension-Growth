/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameTwistCohomology
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveInteriorExcision
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts

/-! The finite punctures of the middle extension in the bounded-phase scalar dilation argument. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Opposite
open scoped WithZero
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleBaseChange
open EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist KloostermanPolynomialCover
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- At a finite geometric place the entire inertia representation is
unchanged. In particular the fixed spaces giving the boundary stalks
of the middle extension agree inside the original vector space. -/
theorem polynomialTwist_finiteInertia {k K S V : Type} [Field k] [Fintype k]
    [Field K] [Algebra k K] [Field S] [AddCommGroup V] [Module S V]
    (ψ : AddChar k S) (P : Polynomial K) {z : GenericPoint K}
    (root : z^Fintype.card k-z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (ρ τ : Representation S (GeometricGroup K) V)
    (twist : ∀ g v, τ g v = (character ψ root g : S) • ρ g v)
    (v : Valuation (RatFunc K) ℤᵐ⁰) [v.IsTrivialOn K] (finite : ¬v.IsEquiv (infinity K))
    (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = v.valuationSubring) :
    let I := (O.inertiaSubgroup (RatFunc K)).map (O.decompositionSubgroup (RatFunc K)).subtype
    τ.comp I.subtype = ρ.comp I.subtype := by
  dsimp only
  ext g w
  change τ g.val w = ρ g.val w
  rw [twist, show character ψ root g.val = 1 from polynomialCharacter_finiteInertia ψ P root v finite O above g.property,
    Units.val_one, one_smul]

section Middle
variable {U W : Scheme.{0}} (u : U ⟶ W) [IsOpenImmersion u] (S : Type) [Field S]
local notation "M" => ModuleCat.{0} S

/-- Restricting the ordinary direct image along the same open immersion
recovers the original sheaf. -/
def curveOpenDirectImageRestriction (F : Sheaf U.smallEtaleTopology M) :
    (arithmeticPullback u M).obj ((push u S).obj F) ≅ F := by
  let adj : openSite u ⊣ etaleBaseChange u :=
    MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ u (inferInstance : Etale u) trivial
  let e := asIso adj.unit
  refine (arithmeticPullbackOpenRestriction M u).app _ ≪≫ (fullyFaithfulSheafToPresheaf _ _).preimageIso ?_
  refine NatIso.ofComponents (fun T ↦ F.obj.mapIso ((e.app T.unop).op)) ?_
  intro X Y f
  change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
  simp only [← Functor.map_comp]
  exact congrArg (fun h ↦ F.obj.map h.op) (adj.unit.naturality f.unop).symm

/-- A global section of the ordinary direct image is detected on any étale
neighbourhood meeting the lisse open. -/
private theorem directImage_section_detected [PreirreducibleSpace U]
    (F : Sheaf U.smallEtaleTopology M) {P : ObjectProperty M} (lisse : F.IsLocallyConstantIn U.smallEtaleTopology P)
    (B : W.Etale) [Nonempty ((etaleBaseChange u).obj B).left]
    (s : ((push u S).obj F).obj.obj (op (baseObject W)))
    (zero : ((push u S).obj F).obj.map (toBase B).op s = 0) : s = 0 := by
  let D := etaleBaseChange u
  let adj : openSite u ⊣ D := MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ u (inferInstance : Etale u) trivial
  have : PreservesLimitsOfSize.{0,0} D := adj.rightAdjoint_preservesLimits
  let T := D.obj (baseObject W)
  let term := IsTerminal.ofUniqueHom (fun B : W.Etale ↦ toBase B) (fun _ h ↦ eq_toBase h)
  let tT := IsTerminal.isTerminalObj D _ term
  let V := D.obj B
  let f := D.map (toBase B)
  change F.obj.obj (op T) at s
  change F.obj.map f.op s = 0 at zero
  apply section_eq_zero_of_dense_on F ((F.isLocallyConstantIn_iff P).mp lisse T) s
  intro A g hA
  have := (bot_not_cover_iff A).mp hA
  let b := pullback.fst A.hom V.hom
  let c := pullback.snd A.hom V.hom
  let Z : U.Etale := Scheme.Etale.mk (b ≫ A.hom)
  let l : Z ⟶ A := MorphismProperty.Over.homMk b rfl
  let r : Z ⟶ V := MorphismProperty.Over.homMk c pullback.condition.symm
  refine ⟨Z,l,(bot_not_cover_iff Z).mpr (nonempty_fiberProduct (S := U) (V := A.left) (W := V.left) A.hom V.hom),?_⟩
  rw [tT.hom_ext (l ≫ g) (r ≫ f), op_comp, Functor.map_comp_apply, zero, map_zero]

/-- A middle extension on the affine curve has no compact global sections.
The sheaf may have nonzero invariant stalks at its finite punctures. -/
theorem middleExtension_compactZero [PreirreducibleSpace U]
    {X : Scheme.{0}} (j : W ⟶ X) [IsOpenImmersion j]
    (boundary : ∃ x ∈ closure (Set.range (u ≫ j)), x ∉ Set.range j)
    (F : Sheaf U.smallEtaleTopology M) {P : ObjectProperty M} (lisse : F.IsLocallyConstantIn U.smallEtaleTopology P) :
    Subsingleton ((fourierCompactModuleFunctor j S 0).obj ((push u S).obj F)) := by
  let J := (push u S).obj F
  let G := (extensionByZero j S).obj J
  apply degreeZero_of_globalSections_isZero G
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro s
  obtain ⟨x,cl,hx⟩ := boundary
  obtain ⟨V,v,hv,hzero⟩ := exists_zero_neighbourhood G (geometricPoint x) (extensionByZero_boundary j J x hx) s
  have mem : x ∈ Set.range V.hom := ⟨v,hv.trans (geometricPoint_image x)⟩
  obtain ⟨_,inside,y,rfl⟩ := mem_closure_iff.mp cl (Set.range V.hom) V.hom.isOpenMap.isOpen_range mem
  let B : W.Etale := Scheme.Etale.mk (pullback.snd V.hom j)
  let a : (openSite j).obj B ⟶ V := MorphismProperty.Over.homMk (pullback.fst V.hom j) pullback.condition
  have hit : u y ∈ Set.range B.hom := by
    change u y ∈ Set.range (pullback.snd V.hom j)
    rw [Scheme.Pullback.range_snd]
    exact inside
  have hit' : y ∈ Set.range (pullback.snd B.hom u) := by rw [Scheme.Pullback.range_snd]; exact hit
  have : Nonempty ((etaleBaseChange u).obj B).left := ⟨hit'.choose⟩
  let T := (openSite j).obj (baseObject W)
  let t := G.obj.map (toBase T).op s
  let e := restrictionIso j J
  let sW := e.inv.hom.app (op (baseObject W)) t
  have van : J.obj.map (toBase B).op sW = 0 := by
    rw [show J.obj.map (toBase B).op sW = _ from (e.inv.hom.naturality_apply (toBase B).op t).symm]
    change e.inv.hom.app (op B) (G.obj.map ((openSite j).map (toBase B)).op t) = 0
    rw [show G.obj.map ((openSite j).map (toBase B)).op t = 0 by
      rw [restrict_global, ← restrict_global G a, hzero, map_zero], map_zero]
  have z := directImage_section_detected u S F lisse B sW van
  apply eq_zero_of_restrict_of_boundary G T s
  · exact ((ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (e.inv.hom.app (op (baseObject W)))))
      (z.trans (map_zero _).symm)
  · intro w hw
    rw [show T.hom = j from Category.id_comp j] at hw
    exact extensionByZero_boundary j J w hw

variable {K : Type} [Field K] [IsAlgClosed K] (j : W ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
    [Finite {w : W // w ∉ Set.range u}]

/-- Filling the finite punctures by the actual ordinary direct image preserves
compact cohomology in all degrees at least two. -/
def middleExtension_highCompact (F : Sheaf U.smallEtaleTopology M) (d : ℕ) :
    (fourierCompactModuleFunctor j S (d+2)).obj ((push u S).obj F) ≃+
      (fourierCompactModuleFunctor (u ≫ j) S (d+2)).obj F := by
  have : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType
  let exc := compactCohomology_cofiniteInterior u j (lineBase K) ((push u S).obj F) d
  exact exc.trans (((fourierCompactModuleFunctor (u ≫ j) S (d+2)).mapIso
    (curveOpenDirectImageRestriction u S F)).toLinearEquiv.toAddEquiv)

end Middle

end DimensionGrowth.Fourier

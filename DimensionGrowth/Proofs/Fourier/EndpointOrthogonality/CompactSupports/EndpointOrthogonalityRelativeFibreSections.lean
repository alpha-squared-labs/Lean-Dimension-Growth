/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactParameterCover

/-! Vanishing of ordinary direct image from vanishing of the global sections of
all geometric fibres. This uses pullback of sections and geometric stalks rather
than a proper base-change theorem. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "globals" X:arg => (sheafSections (Scheme.smallEtaleTopology X) M).obj (op (baseObject X))

private def terminalBase (Z : Scheme.{0}) : IsTerminal (baseObject Z) :=
  IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ h ↦ eq_toBase h)

private theorem hom_from_constant_zero {Z : Scheme.{0}} {F : Sheaf Z.smallEtaleTopology M}
    (van : IsZero ((globals Z).obj F)) {N : M} (a : (constantSheaf Z.smallEtaleTopology M).obj N ⟶ F) : a = 0 :=
  (constantSheafAdj Z.smallEtaleTopology M (terminalBase Z)).homEquiv _ _ |>.injective (van.eq_of_tgt _ _)

private theorem sections_zero_of_geometric_cover {Z : Scheme.{0}} (F : Sheaf Z.smallEtaleTopology M)
    (van : ∀ x : Z, ∃ (V : Scheme.{0}) (v : V ⟶ Z)
      (b : Spec (.of (SeparableClosure (Z.residueField x))) ⟶ V), b ≫ v = geometricPoint x ∧
      IsZero ((globals V).obj ((arithmeticPullback v M).obj F))) : IsZero ((globals Z).obj F) := by
  let adj := constantSheafAdj Z.smallEtaleTopology M (terminalBase Z)
  let N := (globals Z).obj F
  let a := (adj.homEquiv N F).symm (𝟙 N)
  have eq : a = 0 := by
    apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Z).jointlyFaithful M).map_injective
    rintro ⟨_,⟨x⟩⟩
    obtain ⟨V,v,b,hb,h⟩ := van x
    let e := arithmeticPullbackConstant M v N
    have eq' : (arithmeticPullback v M).map a = 0 := by
      have w := hom_from_constant_zero h (e.inv ≫ (arithmeticPullback v M).map a)
      simpa using congrArg (e.hom ≫ ·) w
    change (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.map a = (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.map 0
    rw [Functor.map_zero]
    suffices target : (Scheme.pointSmallEtale (b ≫ v)).sheafFiber.map a = 0 by
      exact Eq.mp (congrArg (fun q ↦ (Scheme.pointSmallEtale q).sheafFiber.map a = 0) hb) target
    let θ := arithmeticPullbackStalk v M b
    rw [← cancel_epi (θ.hom.app _), ← θ.hom.naturality, Functor.comp_map, eq']
    simp
  apply (IsZero.iff_id_eq_zero _).mpr
  calc 𝟙 N = (adj.homEquiv N F) a := ((adj.homEquiv N F).apply_symm_apply _).symm
       _ = 0 := by rw [eq, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

variable {Y B : Scheme.{0}} (f : Y ⟶ B) (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} Λ))

private def etaleTestSections (W : Y.Etale) :
    F.obj.obj (op W) ≅ (globals W.left).obj ((arithmeticPullback W.hom M).obj F) := by
  let W' := (ArtinSchreierTwist.sliceEquiv W).inverse.obj (baseObject W.left)
  let e : W'.left ≅ W := MorphismProperty.Over.isoMk (Iso.refl _) rfl
  exact (F.obj.mapIso e.op) ≪≫ (globals W.left).mapIso ((arithmeticPullbackOverIso M W).app F).symm

/-- If the restriction of a module sheaf has no global sections on any geometric
fibre, its direct image is the zero sheaf on the whole base. -/
theorem directImage_zero_of_geometricSections
    (van : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ B),
      IsZero ((globals (pullback f s)).obj ((arithmeticPullback (pullback.fst f s) M).obj F))) :
    IsZero ((EtaleBaseChange.push f Λ).obj F) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (sheafToPresheaf _ _).map_injective
  ext W : 2
  let A := (etaleBaseChange f).obj W.unop
  have h : IsZero ((globals A.left).obj ((arithmeticPullback A.hom M).obj F)) := by
    apply sections_zero_of_geometric_cover
    intro x
    let z := geometricPoint x
    let t := z ≫ pullback.fst W.unop.hom f
    let s := t ≫ W.unop.hom
    let a := pullback.lift (pullback.snd f s ≫ t) (pullback.fst f s)
      (show (pullback.snd f s ≫ t) ≫ W.unop.hom = pullback.fst f s ≫ f by
        rw [Category.assoc]; exact pullback.condition.symm)
    have zs : (z ≫ A.hom) ≫ f = 𝟙 _ ≫ s := by
      rw [Category.id_comp]
      exact (Category.assoc ..).trans ((congrArg (z ≫ ·) pullback.condition.symm).trans (Category.assoc ..).symm)
    let b := pullback.lift (z ≫ A.hom) (𝟙 _) zs
    refine ⟨pullback f s,a,b,?_,?_⟩
    · apply pullback.hom_ext <;> simp [a,b,t,A,z]
    · have w : a ≫ A.hom = pullback.fst f s := pullback.lift_snd ..
      let e := (arithmeticPullbackComp M a A.hom).symm ≪≫
        eqToIso (congrArg (fun v ↦ arithmeticPullback v M) w)
      exact (van _ s).of_iso ((globals (pullback f s)).mapIso (e.app F))
  exact (h.of_iso (etaleTestSections F A)).eq_of_src _ _

end DimensionGrowth.EndpointOrthogonality

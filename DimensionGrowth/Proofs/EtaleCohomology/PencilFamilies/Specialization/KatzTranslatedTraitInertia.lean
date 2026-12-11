/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilOrderStalkRange
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicMonodromyDegree
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange
import TauCeti.CategoryTheory.Sites.Point.Category
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointStalkMap

/-! Local inertia on the original dyadic module on the affine parameter
line, at the embedding used for the regular monodromy cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Katz.ProjectivePencil
open AffineEtaleStalk EtaleSpecialization EtaleCompactSections EtaleCompactSections.HenselianPoint
open EllipticArtinSchreier DimensionGrowth.Fourier
attribute [local instance] traitHenselian traitResidueClosed
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] (z : Alg K)
local notation "A₀" => PowerSeries (Alg K)
local notation "L₀" => FractionRing (A₀)
local notation "W₀" => AlgebraicClosure (L₀)
local notation "b" => (algebraMap (A₀) (L₀)).comp (traitMap (k := K) z)
local notation "sp" => specializationAt (k := K) z

/-- Identity on the source field identifies the affine-coordinate action
with the action on the geometric generic point of the strict trait. -/
theorem traitStalkAction_fixed_of_specialization {A B L W Λ : Type} [CommRing A] [CommRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    [Field L] [Field W] [IsAlgClosed W] [Algebra L W] [Ring Λ]
    (u : A →+* B) (v : B →+* L)
    (T : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} Λ))
    (surj : Function.Surjective (stalkMap (Spec.map (CommRingCat.ofHom u))
      (Spec.map (CommRingCat.ofHom (algebraMap L W)) ≫ Spec.map (CommRingCat.ofHom v)) T))
    (γ : Gal(W/L)) : stalkAction (v.comp u) T γ = 1 := by
  let t := Spec.map (CommRingCat.ofHom u)
  let η := Spec.map (CommRingCat.ofHom v)
  let p : GeometricPoint (Spec (.of A)) := ⟨W,Spec.map (CommRingCat.ofHom ((algebraMap L W).comp (v.comp u)))⟩
  let q : GeometricPoint (Spec (.of A)) := ⟨W,(Spec.map (CommRingCat.ofHom (algebraMap L W)) ≫ η) ≫ t⟩
  let cmp : GeometricPoint.Hom p q := ⟨𝟙 _,by
    rw [Category.id_comp]
    change (Spec.map _ ≫ Spec.map _) ≫ Spec.map _ = Spec.map _
    rw [Category.assoc,← Spec.map_comp,← Spec.map_comp]
    rfl⟩
  let d := smallEtalePointHom _ cmp
  have : IsIso d := smallEtalePointHom_isIso _ cmp
  let g := galoisEnd t η γ
  have comm : pointMap (v.comp u) γ ≫ d = d ≫ g := by
    apply GrothendieckTopology.Point.hom_ext
    ext U y
    apply Over.OverMorphism.ext
    let σ := Spec.map (CommRingCat.ofHom γ.toRingHom)
    change σ ≫ 𝟙 _ ≫ y.left = 𝟙 _ ≫ σ ≫ y.left
    simp only [Category.id_comp]
  have rel := congrArg (fun m ↦ (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ) m).app T) comm
  simp only [GrothendieckTopology.Point.Hom.sheafFiber_comp,NatTrans.comp_app] at rel
  have localId : g.sheafFiber.app T = 𝟙 _ := galois_eq_id_of_surjective t η γ T surj
  rw [localId,Category.id_comp] at rel
  exact congrArg ModuleCat.Hom.hom ((cancel_epi (d.sheafFiber.app T)).mp (rel.trans (Category.comp_id _).symm))

/-- In every critical or higher cyclic row, each local Galois element acts
as the identity at the translated trait, already at finite precision. -/
theorem cyclicRow_translatedTrait_fixed {n r : ℕ} (P : ProjectivePencil K n r)
    {p : ℕ} [Fact p.Prime] [CharP K p] (odd : p ≠ 2) (m d s q : ℕ) (cap : s ≤ d)
    (geom : P.memberGeometry z d s) (high : d+s+1 ≤ q) (γ : Gal((W₀)/(L₀))) :
    stalkAction (b) ((directImageTower 2 P.projection q).obj (op m)) γ = 1 := by
  have : Flat P.projection := geom.1
  have := MorphismProperty.pullback_snd (P := @IsProper) P.projection (trait (k := K) z) inferInstance
  have cmp := specializationAt_finiteLevel_range P.projection z 2 (Marmon.proper_torsionBaseChange _)
    (Marmon.proper_torsionBaseChange _) (op m) q
  have sga := flatPencil_binary_specialization P.projection z (p := p) odd m d s cap geom.2.2 geom.2.1
  apply traitStalkAction_fixed_of_specialization (traitMap (k := K) z) (algebraMap (A₀) (L₀)) _ _ γ
  rcases high.eq_or_lt with eq | lt
  · subst q
    apply cmp.1.mpr
    exact_mod_cast sga.1
  · exact (cmp.2.mpr (sga.2 q (by exact_mod_cast lt))).surjective

end DimensionGrowth.Katz.ProjectivePencil

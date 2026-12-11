/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierStrictTrait
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleStalkFrobeniusPowers

/-! Geometric specialization along a strict local scheme, as used in
SGA 7 I, Exposé I, §2 and Corollaire 4.3, and Katz, Theorem 13.
A lift of its closed point through an étale neighbourhood extends uniquely
over the local scheme. Restricting the lift to the geometric generic
point gives the specialization on sheaf stalks. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DimensionGrowth.EtaleCompactSections.HenselianPoint

namespace DimensionGrowth.EtaleSpecialization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : CommRingCat.{0}} [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
  {S : Scheme.{0}} (j : Spec R ⟶ S) {Ω : Type} [Field Ω] [IsSepClosed Ω] (η : Spec (.of Ω) ⟶ Spec R)

local notation "s" => localClosedPoint R
local notation "Φ" => Scheme.pointSmallEtale (s ≫ j)
local notation "Ψ" => Scheme.pointSmallEtale (η ≫ j)

theorem uniqueLift (U : S.Etale) (x : (Φ).fiber.obj U) :
    ∃! g : Spec R ⟶ U.left, g ≫ U.hom = j ∧ s ≫ g = x.left := by
  let u : Spec (.of (IsLocalRing.ResidueField R)) ⟶ pullback U.hom j :=
    pullback.lift x.left s (show x.left ≫ U.hom = s ≫ j from Over.w x)
  obtain ⟨g,⟨over,closed⟩,uniq⟩ := existsUnique_lift_localClosedPoint R
    (pullback.snd U.hom j) u (pullback.lift_snd ..)
  refine ⟨g ≫ pullback.fst _ _,⟨?_,?_⟩,fun h ⟨hw,hs⟩ ↦ ?_⟩
  · rw [Category.assoc,pullback.condition,←Category.assoc,over,Category.id_comp]
  · rw [←Category.assoc,closed]
    exact pullback.lift_fst ..
  have eq := uniq (pullback.lift h (𝟙 _) (by simp [hw]))
    ⟨pullback.lift_snd ..,pullback.hom_ext (by simp [u,hs]) (by simp [u])⟩
  rw [←eq,pullback.lift_fst]

/-- The unique trait lift of a chosen special point of an étale neighbourhood. -/
def lift (U : S.Etale) (x : (Φ).fiber.obj U) : Spec R ⟶ U.left := (uniqueLift j U x).exists.choose

theorem lift_spec (U : S.Etale) (x : (Φ).fiber.obj U) :
    lift j U x ≫ U.hom = j ∧ s ≫ lift j U x = x.left := (uniqueLift j U x).exists.choose_spec

/-- The actual morphism of small étale points for the chosen specialization. -/
def point : Ψ ⟶ Φ := by
  refine ⟨{ app := fun U ↦ ↾fun x ↦ Over.homMk (η ≫ lift j U x)
              ((Category.assoc η (lift j U x) U.hom).trans (congrArg (η ≫ ·) (lift_spec j U x).1))
            naturality := ?_ }⟩
  intro U V f
  apply ConcreteCategory.hom_ext
  intro x
  apply Over.OverMorphism.ext
  let y := (Φ).fiber.map f x
  have uniq := uniqueLift j V y
  have eq : lift j U x ≫ f.left = lift j V y := uniq.unique
    ⟨by rw [Category.assoc,MorphismProperty.Over.w,(lift_spec j U x).1],
      by rw [←Category.assoc,(lift_spec j U x).2]; rfl⟩ (lift_spec j V y)
  exact (congrArg (η ≫ ·) eq.symm).trans (Category.assoc ..).symm

variable {Λ : Type} [Ring Λ]

/-- Special-to-geometric-generic map, natural in the coefficient sheaf
(in particular, for each higher direct image of a proper pencil). -/
def stalkMap (T : Sheaf S.smallEtaleTopology (ModuleCat.{0} Λ)) :
    (Φ).sheafFiber.obj T ⟶ (Ψ).sheafFiber.obj T := (point j η).sheafFiber.app T

theorem stalkMap_natural {T T' : Sheaf S.smallEtaleTopology (ModuleCat.{0} Λ)} (f : T ⟶ T') :
    (Φ).sheafFiber.map f ≫ stalkMap j η T' = stalkMap j η T ≫ (Ψ).sheafFiber.map f :=
  (point j η).sheafFiber.naturality f

/-- Precomposition with an automorphism of the geometric field over the
trait acts on lifts to every étale neighbourhood. -/
def genericEnd (h : Spec (.of Ω) ⟶ Spec (.of Ω)) (over : h ≫ η = η) : Ψ ⟶ Ψ := by
  let e : Over.mk (η ≫ j) ⟶ Over.mk (η ≫ j) :=
    Over.homMk h ((Category.assoc h η j).symm.trans (congrArg (· ≫ j) over))
  exact ⟨Functor.whiskerLeft (Scheme.Etale.forget S) (coyoneda.map e.op)⟩

theorem genericEnd_comp_point (h : Spec (.of Ω) ⟶ Spec (.of Ω)) (over : h ≫ η = η) :
    genericEnd j η h over ≫ point j η = point j η := by
  apply GrothendieckTopology.Point.hom_ext
  ext U x
  apply Over.OverMorphism.ext
  change h ≫ η ≫ lift j U x = η ≫ lift j U x
  rw [←Category.assoc,over]

variable {K : Type} [Field K] [Algebra K Ω] (t : Spec (.of K) ⟶ Spec R)
local notation "iη" => Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ t

omit [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)] [IsSepClosed Ω] in
theorem galois_over (g : Gal(Ω/K)) :
    Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ (iη) = (iη) := by
  let h := Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)
  have eq : h ≫ Spec.map (CommRingCat.ofHom (algebraMap K Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
    rw [←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext g.commutes))
  exact (Category.assoc h _ t).symm.trans (congrArg (· ≫ t) eq)

/-- Local Galois action on the geometric generic point of a strict
trait, with K its fraction field in the application to a pencil. -/
def galoisEnd (g : Gal(Ω/K)) :
    Scheme.pointSmallEtale ((iη) ≫ j) ⟶ Scheme.pointSmallEtale ((iη) ≫ j) :=
  genericEnd j (iη) _ (galois_over t g)

/-- All vectors in the image of specialization are fixed by the local
Galois action. This applies in particular to each higher direct image. -/
theorem stalkMap_galois (g : Gal(Ω/K)) (T : Sheaf S.smallEtaleTopology (ModuleCat.{0} Λ)) :
    stalkMap j (iη) T ≫ (galoisEnd j t g).sheafFiber.app T = stalkMap j (iη) T := by
  have eq : galoisEnd j t g ≫ point j (iη) = point j (iη) :=
    genericEnd_comp_point j (iη) _ (galois_over t g)
  simpa [stalkMap] using congrArg (fun a ↦ GrothendieckTopology.Point.Hom.sheafFiber a |>.app T) eq

/-- At the critical degree of Katz's Theorem 13 a surjective
specialization forces the inertia action on the generic stalk to be trivial. -/
theorem galois_eq_id_of_surjective (g : Gal(Ω/K)) (T : Sheaf S.smallEtaleTopology (ModuleCat.{0} Λ))
    (surj : Function.Surjective (stalkMap j (iη) T)) : (galoisEnd j t g).sheafFiber.app T = 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext y
  obtain ⟨x,rfl⟩ := surj y
  exact ConcreteCategory.congr_hom (stalkMap_galois j t g T) x

end DimensionGrowth.EtaleSpecialization

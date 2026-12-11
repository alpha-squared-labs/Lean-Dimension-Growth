/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilSpecialization
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.Henselian.Basic

/-! A specialization at each geometric parameter t of Katz's pencil.
The strictly henselian trait Ω[[s]] maps to the parameter line by
T ↦ t+s. Its closed point evaluates at t and its generic point lies
over the generic point of the line. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open DimensionGrowth.EtaleSpecialization DimensionGrowth.EtaleCompactSections.HenselianPoint
open scoped PowerSeries Polynomial
namespace DimensionGrowth.Katz.ProjectivePencil
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
local notation "A" => Ω⟦X⟧
local notation "K" => FractionRing A
local notation "L" => AlgebraicClosure K

/-- The coordinate map of the completed geometric trait. -/
def traitMap (t : Ω) : k[X] →+* A :=
  Polynomial.coeToPowerSeries.ringHom.comp ((taylorEquiv t).toRingHom.comp
    (Polynomial.mapRingHom (algebraMap k Ω)))

omit [IsAlgClosed Ω] in
theorem traitMap_injective (t : Ω) : Function.Injective (traitMap (k:=k) t) :=
  (Polynomial.coe_injective Ω).comp ((taylor_injective t).comp
    (Polynomial.map_injective _ (algebraMap k Ω).injective))

omit [IsAlgClosed Ω] in
theorem traitMap_closed (t : Ω) (p : k[X]) :
    PowerSeries.residueFieldOfPowerSeries (IsLocalRing.residue A (traitMap t p)) =
      p.eval₂ (algebraMap k Ω) t := by
  change PowerSeries.constantCoeff (↑(taylor t (p.map (algebraMap k Ω))) : A) = _
  rw [Polynomial.constantCoeff_coe,taylor_coeff_zero,← Polynomial.eval₂_eq_eval_map]

omit [IsAlgClosed Ω] in
theorem traitHenselian : HenselianLocalRing (CommRingCat.of A) := by
  change HenselianLocalRing A
  have : IsAdicComplete (IsLocalRing.maximalIdeal A) A := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  exact TauCeti.IsAdicComplete.henselianLocalRing _

theorem traitResidueClosed : IsAlgClosed (IsLocalRing.ResidueField (CommRingCat.of A)) := by
  change IsAlgClosed (IsLocalRing.ResidueField A)
  let e : IsLocalRing.ResidueField A ≃+* Ω := PowerSeries.residueFieldOfPowerSeries
  constructor
  intro p
  have inv : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
    RingHom.ext e.symm_apply_apply
  simpa only [Polynomial.map_map,inv,Polynomial.map_id] using
    (IsAlgClosed.splits (p.map e.toRingHom)).map e.symm.toRingHom

attribute [local instance] traitHenselian traitResidueClosed

abbrev trait (t : Ω) := Spec.map (CommRingCat.ofHom (traitMap (k:=k) t))
abbrev genericLift := Spec.map (CommRingCat.ofHom (algebraMap A K))
abbrev geometricLift := Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ genericLift (Ω:=Ω)

abbrev closedEtalePoint (t : Ω) : (Spec (.of k[X])).smallEtaleTopology.Point :=
  Scheme.pointSmallEtale (localClosedPoint (.of A) ≫ trait (k:=k) t)

omit [IsAlgClosed Ω] in
/-- The geometric generic point maps to the zero prime in k[T]. -/
theorem traitMap_generic (t : Ω) :
    RingHom.ker (((algebraMap K L).comp (algebraMap A K)).comp (traitMap (k:=k) t)) = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot _).mp ((algebraMap K L).injective.comp
    ((IsFractionRing.injective A K).comp (traitMap_injective t)))

/-- Specialization of étale points with the special parameter and the
generic extension chosen explicitly. -/
def specializationAt (t : Ω) :
    Scheme.pointSmallEtale (geometricLift (Ω:=Ω) ≫ trait (k:=k) t) ⟶ closedEtalePoint (k:=k) t :=
  point (trait t) (geometricLift (Ω:=Ω))

variable {n r : ℕ} (F : ProjectivePencil k n r) (t : Ω) (i : ℕ)
local notation "D" => directImageTower 2 F.projection i

/-- On the actual rational generic stalk at a critical parameter,
surjectivity makes the full local Galois action trivial. -/
theorem inertia_trivial_at (surj : Function.Surjective (rationalStalkMap 2 D (specializationAt (k:=k) t)))
    (g : Gal(L/K)) :
    rationalStalkMap 2 D (galoisEnd (trait t) (genericLift (Ω:=Ω)) g) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext y
  obtain ⟨x,rfl⟩ := surj y
  exact ConcreteCategory.congr_hom (directImage_specialization_fixed 2 F.projection (R:=.of A)
    (trait t) (genericLift (Ω:=Ω)) i g) x

end DimensionGrowth.Katz.ProjectivePencil

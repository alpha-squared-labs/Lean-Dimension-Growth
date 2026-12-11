/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicCoefficientExact
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneCoefficientReductions
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperCoefficientFiniteness
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilTrait
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFiniteLevelDivision
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange
import StacksFrontier.Homology.DerivedIndexing.Basic
import TauCeti.CategoryTheory.Sites.Limits

/-! Finite generation for the original proper higher direct-image stalks through their coefficient tower. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace DimensionGrowth.EtaleSpecialization
open DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "R" => ℤ_[ℓ]
local notation "mℓ" => Ideal.span ({(ℓ : R)} : Set R)
local notation "Q" n:arg => Ideal.Quotient.mk ((mℓ) ^ (n+1))
local notation "D" => coefficientTower ℓ

private theorem towerStep_mk (n : ℕ) (a : R) :
    (D).map (homOfLE n.le_succ).op ((Q (n+1)) a) = (Q n) a := by
  simp only [coefficientTower, Functor.ofOpSequence_map_homOfLE_succ]
  rfl

private theorem towerMap_mk {i j : ℕ} (h : i ≤ j) (a : R) :
    (D).map (homOfLE h).op ((Q j) a) = (Q i) a := by
  induction j, h using Nat.le_induction with
  | base => exact ConcreteCategory.congr_hom ((D).map_id (op i)) ((Q i) a)
  | succ j h ih =>
    have fac : (homOfLE (Nat.le_succ_of_le h)).op =
        (homOfLE (Nat.le_succ j)).op ≫ (homOfLE h).op := Subsingleton.elim _ _
    rw [fac, (D).map_comp]
    change (D).map _ ((D).map (homOfLE j.le_succ).op ((Q (j+1)) a)) = _
    rw [towerStep_mk]
    exact ih

private def towerShift (n : ℕ) : (D).obj (op n) ⟶ (D).obj (op (n+1)) :=
  ModuleCat.ofHom (((mℓ) ^ (n+1)).liftQ ((((mℓ) ^ (n+1+1)).mkQ).comp ((ℓ : R) • LinearMap.id)) (by
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (ℓ : R) * x ∈ (mℓ) ^ (n+1+1)
    rw [pow_succ']
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hx))

private theorem towerShift_mk (n : ℕ) (x : R) : towerShift ℓ n ((Q n) x) = (Q (n+1)) ((ℓ:R)*x) := rfl

/-- The given reductions, together with multiplication by ℓ, form the short
exact sequences to the first level used in integral compact cohomology. -/
theorem coefficientTower_firstReductions : Deligne.HasFirstCoefficientReductions ℓ (D) := by
  intro n
  let u := towerShift ℓ n
  let r := (D).map (homOfLE (Nat.zero_le (n+1))).op
  have zero : u ≫ r = 0 := by
    ext a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := (mℓ)^(n+1)) a
    change r (towerShift ℓ n ((Q n) a)) = 0
    rw [towerShift_mk, show r ((Q (n+1)) _) = (Q 0) _ from towerMap_mk ℓ _ _]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa only [Nat.zero_add, pow_one, Ideal.mem_span_singleton] using (dvd_mul_right (ℓ:R) a)
  refine ⟨u, ?_, ?_, zero, ?_⟩
  · ext a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := (mℓ)^(n+1+1)) a
    change towerShift ℓ n ((D).map _ ((Q (n+1)) a)) = ℓ • (Q (n+1)) a
    rw [towerMap_mk, towerShift_mk, map_mul, map_natCast, nsmul_eq_mul]
  · ext a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := (mℓ)^(n+1)) a
    change (D).map _ (towerShift ℓ n ((Q n) a)) = ℓ • (Q n) a
    rw [towerShift_mk, towerMap_mk, map_mul, map_natCast, nsmul_eq_mul]
  · refine {
      mono_f := (ModuleCat.mono_iff_injective _).2 ?_
      epi_g := (ModuleCat.epi_iff_surjective _).2 ?_
      exact := (ShortComplex.mk u r zero).moduleCat_exact_iff_ker_sub_range.2 ?_}
    · intro a ha
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := (mℓ)^(n+1+1)) a
      change r ((Q (n+1)) a) = 0 at ha
      rw [show r ((Q (n+1)) a) = (Q 0) a from towerMap_mk ℓ _ _] at ha
      have h := Ideal.Quotient.eq_zero_iff_mem.mp ha
      rw [pow_one, Ideal.mem_span_singleton] at h
      obtain ⟨b,rfl⟩ := h
      exact ⟨(Q n) b,towerShift_mk ℓ n b⟩
    · apply (injective_iff_map_eq_zero u.hom).2
      intro a ha
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := (mℓ)^(n+1)) a
      change (Q (n+1)) ((ℓ:R)*a) = 0 at ha
      apply Ideal.Quotient.eq_zero_iff_mem.2
      have h := Ideal.Quotient.eq_zero_iff_mem.mp ha
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ'] at h
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)).mp h
    · intro a
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := (mℓ)^(0+1)) a
      exact ⟨(Q (n+1)) a, towerMap_mk ℓ _ _⟩

section Stalks
attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y) (q : ℕ)
local notation "M" => ModuleCat.{0} R
local notation "P" => (Scheme.pointSmallEtale s).sheafFiber (A := (M))
local notation "C" => constantSheaf X.smallEtaleTopology (M)
local notation "G" => ((etaleBaseChange f).sheafPushforwardContinuous (M) Y.smallEtaleTopology X.smallEtaleTopology)
local notation "J" => (C) ⋙ (G).rightDerived q ⋙ (P)
local notation "V" => directImageTower ℓ f q ⋙ (P)

/-- The kernel of reduction at the first precision on a proper geometric stalk
is divisible by ℓ inside the integral inverse limit. -/
theorem properAdicStalk_divide (x : ↑(limit (V))) (hx : limit.π (V) (op 0) x = 0) :
    ∃ y : ↑(limit (V)), ℓ • y = x := by
  let H := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (G)
  have : ((G).rightDerived q).Additive := H.additive q
  have : (C).Additive := Functor.additive_of_preserves_binary_products _
  have : (P).Additive := Functor.additive_of_preserves_binary_products _
  have : ∀ i, Finite ((V).obj i) := EtaleBaseChange.finite_stalkTower_of_stacks0GLH
    f s ℓ (Marmon.proper_torsionBaseChange f) (EtaleBaseChange.compactFinitenessBoundedBelow_proved _) q
  have red := coefficientTower_firstReductions ℓ
  unfold Deligne.HasFirstCoefficientReductions at red
  choose incl _ ru z ses using red
  apply Deligne.finiteTower_divide_of_exact_reductions ℓ (V) (fun n ↦ (J).map (incl n)) _ _ x hx
  · intro n
    exact (Functor.map_comp (J) _ _).symm.trans (((J).congr_map (ru n)).trans (by rw [(J).map_nsmul, (J).map_id]; rfl))
  · intro n x hx
    let T := ShortComplex.mk (incl n) _ (z n)
    have h := H.exact_map ((ses n).map_of_exact (C)) q
    change ((T.map (C)).map ((G).rightDerived q)).Exact at h
    exact (((T.map (C)).map ((G).rightDerived q)).map (P)).moduleCat_exact_iff_ker_sub_range.mp
      (h.map (P)) hx

/-- Stacks 095T and 0GLH give finitely generated integral geometric stalks
for a proper morphism and the original tower of constant ℓ-power coefficients. -/
theorem properAdicStalk_finite :
    Module.Finite ℤ_[ℓ] ↑(adicStalk ℓ (directImageTower ℓ f q) (Scheme.pointSmallEtale s)) := by
  have : ((G).rightDerived q).Additive := (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (G)).additive q
  have : (C).Additive := Functor.additive_of_preserves_binary_products _
  have : (P).Additive := Functor.additive_of_preserves_binary_products _
  have : ∀ i, Finite ((V).obj i) := EtaleBaseChange.finite_stalkTower_of_stacks0GLH
    f s ℓ (Marmon.proper_torsionBaseChange f) (EtaleBaseChange.compactFinitenessBoundedBelow_proved _) q
  apply Deligne.adicTower_finite_of_firstReduction ℓ (V)
  · intro i x
    have eq := (J).congr_map (coefficientTower_annihilator ℓ i.unop)
    rw [(J).map_nsmul, (J).map_id, (J).map_zero] at eq
    exact ConcreteCategory.congr_hom eq x
  · exact properAdicStalk_divide ℓ f s q

/-- Extension of scalars on the integral stalk gives the finite dimension of the
actual rational ℓ-adic higher direct-image stalk. -/
theorem properRationalStalk_finite :
    FiniteDimensional ℚ_[ℓ] (rationalStalk ℓ (directImageTower ℓ f q) (Scheme.pointSmallEtale s)) := by
  have := properAdicStalk_finite ℓ f s q
  exact inferInstanceAs (Module.Finite ℚ_[ℓ]
    (TensorProduct ℤ_[ℓ] ℚ_[ℓ] ↑(adicStalk ℓ (directImageTower ℓ f q) (Scheme.pointSmallEtale s))))

end Stalks

end DimensionGrowth.EtaleSpecialization

namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleSpecialization

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {n r : ℕ}
    (F : ProjectivePencil k n r) (t : Ω) (i : ℕ)
local notation "D" => directImageTower 2 F.projection i
attribute [local instance] traitResidueClosed traitHenselian

local instance : FiniteDimensional ℚ_[2] (rationalStalk 2 (D) (closedEtalePoint (k := k) t)) :=
  properRationalStalk_finite 2 F.projection _ i

local instance : FiniteDimensional ℚ_[2] (rationalStalk 2 (D)
    (Scheme.pointSmallEtale (geometricLift (Ω := Ω) ≫ trait (k := k) t))) :=
  properRationalStalk_finite 2 F.projection _ i

/-- Coordinates for the actual special and generic stalks of the given proper pencil
at t, in every degree. -/
def geometricStalkSpecialization : StalkSpecialization :=
  F.stalkSpecialization (specializationAt (k := k) t) i

/-- Surjectivity and bijectivity of these coordinate maps are exactly the two
properties of specialization between the geometric rational stalks. -/
theorem geometricStalkSpecialization_range_iff :
    (Function.Surjective (F.geometricStalkSpecialization t i).map ↔
      Function.Surjective (rationalStalkMap 2 (D) (specializationAt (k := k) t))) ∧
    (Function.Bijective (F.geometricStalkSpecialization t i).map ↔
      Function.Bijective (rationalStalkMap 2 (D) (specializationAt (k := k) t))) :=
  ⟨F.stalkSpecialization_surjective_iff _ i, F.stalkSpecialization_bijective_iff _ i⟩

end DimensionGrowth.Katz.ProjectivePencil

namespace DimensionGrowth
open Katz.ProjectivePencil

/-- On the input degrees of Katz's theorem, take the matrix of specialization
on the higher direct image of the given proper complete-intersection pencil. -/
@[expose] def EtaleData.withGeometricPencilSpecialization (E : EtaleData) : EtaleData := by
  classical
  exact { E with specialization := fun q f v t i ↦
    if h : q.IsHomogeneous 2 ∧ f.IsHomogeneous 3 then
      (quadricCubic q f v h.1 h.2).geometricStalkSpecialization t i
    else E.specialization q f v t i }

theorem geometricPencilSpecialization_eq (E : EtaleData) {k : Type} [Field k] [Fintype k] {M : ℕ}
    {q f : Poly k (M+1)} (v : Vec k M) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3)
    (t : Alg k) (i : ℕ) :
    (E.withGeometricPencilSpecialization.specialization q f v t i) =
      (quadricCubic q f v hq hf).geometricStalkSpecialization t i := by
  classical
  simp [EtaleData.withGeometricPencilSpecialization, hq, hf]

end DimensionGrowth

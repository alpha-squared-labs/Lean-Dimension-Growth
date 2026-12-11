/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankOneSectionTrilinear
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateNormalRank
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairDescent

/-! Descent of the four coefficient coordinates in the trilinear case
of the eight-variable endpoint estimates, including residue fields over which the two binary
factors are exchanged. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private def binaryAxis (k : Type) [Field k] (second : Bool) : Submodule k (Vec k 4) where
  carrier := {p | if second then p 0=0 ∧ p 1=0 else p 2=0 ∧ p 3=0}
  zero_mem' := by cases second <;> simp
  add_mem' := by intro p q hp hq; cases second <;> simp_all
  smul_mem' := by intro a p hp; cases second <;> simp_all

/-- Along either of the two binary axes, the four outputs have two
independent copies of every space of translation directions. -/
private theorem segreAxis_variationRank {k : Type} [Field k] (S J : Submodule k (Vec k 4))
    (second : Bool) (axis : S ≤ binaryAxis k second)
    (variation : ∀ p∈S, ∀ x, segreFourValues (x+p)-segreFourValues x ∈ J) :
    finrank k S + finrank k S ≤ finrank k J := by
  let L : (S × S) →ₗ[k] Vec k 4 := {
    toFun := fun z ↦ if second then ![z.1.val 2,z.1.val 3,z.2.val 2,z.2.val 3]
      else ![z.1.val 0,z.2.val 0,z.1.val 1,z.2.val 1]
    map_add' := by intro a b; cases second <;> ext i <;> fin_cases i <;> rfl
    map_smul' := by intro a b; cases second <;> ext i <;> fin_cases i <;> rfl }
  have inside (z : S × S) : L z∈J := by
    obtain ⟨p,q⟩ := z
    have hp := axis p.property
    have hq := axis q.property
    cases second
    · change p.val 2=0 ∧ p.val 3=0 at hp
      change q.val 2=0 ∧ q.val 3=0 at hq
      convert J.add_mem (variation p p.property ![0,0,1,0]) (variation q q.property ![0,0,0,1]) using 1
      ext i; fin_cases i <;> simp [L,segreFourValues,hp.1,hp.2,hq.1,hq.2]
    · change p.val 0=0 ∧ p.val 1=0 at hp
      change q.val 0=0 ∧ q.val 1=0 at hq
      convert J.add_mem (variation p p.property ![1,0,0,0]) (variation q q.property ![0,1,0,0]) using 1
      ext i; fin_cases i <;> simp [L,segreFourValues,hp.1,hp.2,hq.1,hq.2]
  have inj : Function.Injective (L.codRestrict J inside) := by
    rintro ⟨p,q⟩ ⟨r,s⟩ eq
    have coord (i : Fin 4) := congrFun (congrArg Subtype.val eq) i
    cases second <;>
      have zeros := fun x : S ↦ axis x.property <;>
      simp only [binaryAxis,Submodule.mem_mk,Bool.false_eq_true,ite_false,ite_true] at zeros <;>
      apply Prod.ext <;> apply Subtype.ext <;> funext i <;> fin_cases i <;>
      first | exact coord 0 | exact coord 1 | exact coord 2 | exact coord 3 | simp [(zeros _).1,(zeros _).2]
  simpa only [finrank_prod] using LinearMap.finrank_le_finrank_of_injective inj

/-- A space of zero Segre outputs along which all translated differences
span at most as many dimensions as the space itself must vanish. -/
theorem segreFour_zeroProjection {k : Type} [Field k] (S J : Submodule k (Vec k 4))
    (rank : finrank k J ≤ finrank k S) (van : ∀ p∈S, segreFourValues p=0)
    (variation : ∀ p∈S, ∀ x, segreFourValues (x+p)-segreFourValues x ∈ J) : S=⊥ := by
  have cover : (S : Set (Vec k 4)) ⊆ (binaryAxis k false).carrier ∪ (binaryAxis k true).carrier := by
    intro p hp
    have h (i : Fin 4) := congrFun (van p hp) i
    by_cases zero : p 0=0 ∧ p 1=0
    · exact Or.inr zero
    left
    change p 2=0 ∧ p 3=0
    rcases not_and_or.mp zero with n|n
    · exact ⟨(mul_eq_zero.mp (h 0)).resolve_left n,(mul_eq_zero.mp (h 1)).resolve_left n⟩
    · exact ⟨(mul_eq_zero.mp (h 2)).resolve_left n,(mul_eq_zero.mp (h 3)).resolve_left n⟩
  have bound : finrank k S+finrank k S ≤ finrank k J :=
    (plane_le_one_of_union S _ _ cover).elim (fun h ↦ segreAxis_variationRank S J false h variation)
      (fun h ↦ segreAxis_variationRank S J true h variation)
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- The free plane is stable under each residue-field automorphism,
even if the individual binary factors are conjugate. -/
theorem trilinear_freePlane_stable {k : Type} [Field k] (E : Endpoint k 8 4 4)
    (tensor : ∀ x, (fun i ↦ eval x (E.H i))=segreFourValues x) (two : (2:Alg k)≠0)
    (σ : Alg k ≃ₐ[k] Alg k) : geometricPlaneAction 8 σ (geometricEndpointFreePlane E)=geometricEndpointFreePlane E := by
  let V := geometricPlaneAction 8 σ (geometricEndpointFreePlane E)
  let S := V.map (endpointNormalProjection E)
  obtain ⟨J,rk,variation⟩ := endpointConjugate_variationRank E two σ
  have zero : S=⊥ := segreFour_zeroProjection S J rk (by
    rintro _ ⟨p,hp,rfl⟩
    rw [←tensor]
    exact funext (endpointConjugate_normalZero E two σ p hp)) (by
    intro p hp x
    simpa only [tensor] using variation p hp x)
  apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ _)
  intro p hp
  have mem : endpointNormalProjection E p ∈ S := ⟨p,hp,rfl⟩
  exact (Submodule.mem_bot _).mp (zero ▸ mem)

theorem trilinear_freePlane_descends {k : Type} [Field k] [IsGalois k (Alg k)] (E : Endpoint k 8 4 4)
    (tensor : ∀ x, (fun i ↦ eval x (E.H i))=segreFourValues x) (two : (2:Alg k)≠0) :
    finrank k (maximalRationalEndpointSpace E)=4 := by
  let U := geometricEndpointFreePlane E
  have desc := baseSpace_of_galoisStable U (fun σ ↦ by
    rw [←endpointAction_image]
    exact congrArg SetLike.coe (trilinear_freePlane_stable E tensor two σ))
  have rank := congrArg (fun V : Submodule (Alg k) (Vec (Alg k) 8) ↦ finrank (Alg k) V) desc
  rw [baseSpace_finrank] at rank
  exact rank.trans (endpointFramePlane_finrank E.frame)

end DimensionGrowth

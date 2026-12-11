/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularGeometricScalarMoment
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputMoment
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCoordinateCharacters

/-! The square-output fourth moment on the geometric scalar slices of the
regular centre. The scalar triple may lie in any finite extension. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.NineRegular

def squareScalarShape {k : Type} [Field k] (B : Fin 6 → Poly k 2) (c : Poly k 3) : Prop :=
  (∃ e : Vec k 6,e≠0 ∧ ∀ i,B i=C (e i)*X 0^2) ∧ (squareW3 c≠0 ∨ squareLinearZ c≠0)

theorem squareScalarShape_map {k K : Type} [Field k] [Field K] (η : k →+* K)
    {B : Fin 6 → Poly k 2} {c : Poly k 3} (h : squareScalarShape B c) :
    squareScalarShape (fun i ↦ map η (B i)) (map η c) := by
  obtain ⟨⟨e,ne,sq⟩,lead⟩ := h
  refine ⟨⟨fun i ↦ η (e i),fun z ↦ ne (funext fun i ↦ (map_eq_zero η).mp (congrFun z i)),fun i ↦ by simp [sq]⟩,?_⟩
  obtain ⟨w,l,_⟩ := squareMomentCubic_map η c 0
  rw [w,l]
  exact lead.imp (map_ne_zero η).mpr (map_ne_zero η).mpr

theorem geometricSquareScalarMoment (moment : Claim.squareOutputMoment) :
    ∃ D : ℝ,0≤D ∧ ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E]
      [Algebra k E] [FiniteDimensional k E] (ι : E →ₐ[k] Alg k) (ψ : AddChar k ℂ), ψ≠1 → 3<ringChar k →
      ∀ (A : Mat k 6),A.IsSymm → A.det≠0 → ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),
      (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 → squareScalarShape B c →
      ∀ σ ρ p : E,σ≠0 → ∑ w : Vec E (6+3),
      ‖extensionSum (scalarFamily A B c) ι ψ (Fin.append ![σ,ρ,p] w)‖^4≤D*residueSize E^15 := by
  obtain ⟨p₀,C,est⟩ := moment
  refine ⟨max 18 C,(by norm_num : (0:ℝ)≤18).trans (le_max_left ..),?_⟩
  intro k E _ _ _ _ _ _ ι ψ nt char A sym det B c hb hc shape σ ρ p ns
  let η := algebraMap k E
  let χ := extendChar (E:=E) ψ
  let M := A.map η
  let Q := fun i ↦ map η (B i)
  let g := map η c
  have charE : 3<ringChar E := by rwa [←Algebra.ringChar_eq k E]
  have ntE : χ≠1 := BettiPhaseGraph.descendedTraceCharacter_nontrivial ψ nt
  have detE : M.det≠0 := fun h ↦ (map_ne_zero η).mpr det ((η.map_det A).trans h)
  have mapped : squareScalarShape Q g := squareScalarShape_map η shape
  have pos : 0≤residueSize E^15 := pow_nonneg (Nat.cast_nonneg (Fintype.card E)) _
  have cap : ∑ v : Vec E 6,∑ l : Vec E 3,‖inverseSum χ M Q g σ ρ p v l‖^4≤ max 18 C*residueSize E^15 := by
    by_cases good : p₀<ringChar E ∧ σ*ρ*(1-ρ)≠0
    · have bound := est E good.1 χ M Q g σ ρ p ntE (sym.map η) detE good.2
        (fun i ↦ (hb i).map η) (hc.map η) mapped E
      have same : extendChar (E:=E) χ=χ := by ext x;simp [extendChar]
      simp only [same,Algebra.algebraMap_self,MvPolynomial.map_id,RingHom.id_apply] at bound
      exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) pos)
    obtain ⟨⟨e,ne,sq⟩,lead⟩ := mapped
    exact (squareOutputMoment_baseField inverseDifference χ M Q g σ ρ p charE ntE ns (sym.map η) detE
      (fun i ↦ (hb i).map η) (hc.map η) e ne sq lead).trans (mul_le_mul_of_nonneg_right (le_max_left ..) pos)
  rw [←(Fin.appendEquiv (α:=E) 6 3).sum_comp,Fintype.sum_prod_type]
  apply le_trans (le_of_eq ?_) cap
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [geometricScalarTrace ι ψ A B c σ ρ p ns]
  change ‖inverseSum _ _ _ _ _ _ _ (front (n:=3) (Fin.append v l)) (back (m:=6) (Fin.append v l))‖^4=_
  rw [show front (Fin.append v l)=v from funext (Fin.append_left v l),
    show back (Fin.append v l)=l from funext (Fin.append_right v l)]

end DimensionGrowth.NineRegular

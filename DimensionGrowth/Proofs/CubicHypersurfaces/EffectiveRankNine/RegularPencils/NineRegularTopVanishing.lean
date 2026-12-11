/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularGraphTop
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularConstantPhase
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! On the actual three-dimensional masked domain a full-dimensional
level of a regular function is dense in the ambient affine space.
Regularity propagates its value to every retained point. -/
public noncomputable section
open Matrix MvPolynomial Module
open DimensionGrowth.BettiPhaseGraph
namespace DimensionGrowth.NineRegular

private theorem constant_of_denseLevel {K : Type} [Field K] {S : Set (Vec K 3)} {f : Vec K 3 → K}
    (reg : regOn S f) (c : K) (full : affineDim {t∈S | f t=c}=3) : ∀ t∈S, f t=c := by
  intro t ht
  obtain ⟨P,Q,nz,formula⟩ := reg t ht
  let R := (P-C c*Q)*Q
  have eq : R=0 := by
    by_contra nonzero
    have small := dimension_drop_of_equation {x∈S | f x=c} R nonzero (fun x hx ↦ by
      change eval x R=0
      simp only [R,map_mul,map_sub,eval_C]
      by_cases nQ : eval x Q=0
      · rw [nQ,mul_zero]
      · rw [←formula x hx.1 nQ,hx.2,sub_self,zero_mul])
    rw [full] at small
    exact (by decide : ¬(3+1:WithBot ℕ∞)≤3) small
  have zero := congrArg (eval t) eq
  simp only [R,map_mul,map_sub,eval_C,map_zero,mul_eq_zero] at zero
  exact mul_right_cancel₀ nz ((formula t ht nz).trans (sub_eq_zero.mp (zero.resolve_right nz)))

/-- A nonconstant bounded untwisted regular phase on a subset of affine
three-space has zero sixth rank for all sufficiently large characteristics.
All parameters may be geometric points of the bounded family. -/
theorem ternaryTopVanishing (m b : ℕ) : ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
    ∀ (Z : Phase k m 3) (ψ : AddChar k ℂ) (w : Vec (Alg k) m), Z.bounded b → Z.definedOver →
      (∀ z x, x∈Z.domain z → Z.unit z x=1) → ψ≠1 →
      (¬∃ a : Alg k,∀ t∈Z.domain w,Z.value w t=a) → referenceEtale.rank Z ψ w 6=0 := by
  obtain ⟨a,level⟩ := originalTopLevel m 3 b
  refine ⟨max 2 a,?_⟩
  intro k _ _ large Z ψ w size desc unit nt nonconstant
  have odd := ne_of_gt ((le_max_left ..).trans_lt large)
  by_contra live
  have ambient := (affineDim_mono (Set.subset_univ (Z.domain w))).trans_eq (affineDim_univ 3)
  have full : affineDim (Z.domain w)=3 := by
    rcases dimAtMost_of_affineDim_le _ ambient with empty | ⟨d,dim,hd⟩
    · exact (nonconstant ⟨0,fun t ht ↦ (empty ▸ ht : t∈(∅ : Set _)).elim⟩).elim
    by_cases eq : d=3
    · simpa only [eq,Nat.cast_ofNat] using dim
    · have low : d≤2 := by omega
      exact (live (geometricGraphRanks_above_dimension referenceEtaleGraphSeed geometricCoefficientEmbedding Z size w odd ψ
        (d:=2) (dim.le.trans (by exact_mod_cast low)) (by decide))).elim
  obtain ⟨v,fibre⟩ := level k ((le_max_right ..).trans_lt large) Z ψ size desc nt
    unit w 3 (by decide) full live
  have reg := section_regular_of_bounded (Z.geometricFibre w) (Z.geometricFibre_bounded size w) ((0:Fin 2).natAdd 3)
  have val (t : Vec (Alg k) 3) : sectionPoint ((Z.geometricFibre w).value 0) ((Z.geometricFibre w).unit 0) t
      ((0:Fin 2).natAdd 3)=Z.value w t := Fin.append_right .. 
  simp only [val] at reg
  exact nonconstant ⟨v,constant_of_denseLevel reg v fibre⟩

/-- Vanishing in degree six for the actual nine-variable phase at a fixed
regular pair, on both original endpoint deletions and every geometric
frequency in the original nine variables. -/
theorem referenceTopVanishing :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k),
      σ≠0 → (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
      ∀ (ψ : AddChar k ℂ) (w : Vec (Alg k) (6+3)), ψ≠1 →
      let Z := phase A B c σ ρ p
      (¬∃ a : Alg k,∀ t∈Z.domain w,Z.value w t=a) → referenceEtale.rank Z ψ w 6=0 := by
  obtain ⟨p₀,van⟩ := ternaryTopVanishing (6+3) 13
  refine ⟨p₀,?_⟩
  intro k _ _ large A B c σ ρ p ns hb hc ψ w nt Z nonconstant
  exact van k large Z ψ w (bounded A B c σ ρ p ns hb hc) (definedOver A B c σ ρ p) (fun _ _ _ ↦ rfl) nt nonconstant

/-- A nonzero sixth geometric rank at a fixed scalar pair forces the
completed-square frequency equations and vanishing residual cubic. -/
theorem referenceSixthRank_equations :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)], p₀<ringChar k →
      ∀ (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k),
      A.IsSymm → σ≠0 → (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
      ∀ (ψ : AddChar k ℂ) (w : Vec (Alg k) (6+3)), ψ≠1 →
      let η := algebraMap k (Alg k)
      let v := front (n:=3) w
      referenceEtale.rank (phase A B c σ ρ p) ψ w 6≠0 →
      c=0 ∧ back (m:=6) w=0 ∧ quad (A.map η) v=0 ∧
        ∀ z : Vec (Alg k) 2,quad (A.map η) (fun i ↦ eval₂Hom η z (B i))=0 ∧
          dot (fun i ↦ eval₂Hom η z (B i)) ((A.map η) *ᵥ v)=0 := by
  obtain ⟨p₀,van⟩ := referenceTopVanishing
  refine ⟨p₀,?_⟩
  intro k _ _ _ large A B c σ ρ p sym ns hb hc ψ w nt η v live
  obtain ⟨a,constant⟩ := not_not.mp (fun nc ↦ live (van k large A B c σ ρ p ns hb hc ψ w nt nc))
  obtain ⟨cz,lz,_,isotropic,orth⟩ := (phaseConstantCriterion A sym B hb c hc σ ρ p ns w a).mp constant
  exact ⟨cz,lz,isotropic,orth⟩

end DimensionGrowth.NineRegular

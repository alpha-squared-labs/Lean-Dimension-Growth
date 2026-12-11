/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryTwistExceptional
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal
import all DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! The four singular rows for the complete nonopposite scalar piece
follow from `Claim.topDegreeTwists` on the exact two-dimensional fibres of the polynomial
family. The other fibres require only uniform point counting. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

private theorem singularDim_bound : ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (M : SixPolarBinaryModel k)
    (ψ : AddChar k ℂ) (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) (r : ℕ),
    dimAtMost (M.binaryTwists.domain (extendVec (algebraMap k (Alg k)) (joinedBase p v h w))) r →
    ‖M.zeroTransform ψ p l v d h w‖≤C*(residueSize k)^(5+r) := by
  obtain ⟨b,cx⟩ := binaryTwists_joint_complexity
  obtain ⟨A,count⟩ := finiteFieldConstructible_count b 5
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro k _ _ M ψ p l v d h w r dim
  let z := extendVec (algebraMap k (Alg k)) (joinedBase p v h w)
  let X := M.binaryTwists.domain z
  have raw := (cx k M).fibre z
  have eq : {x | Fin.append z x∈joint M.binaryTwists.domain}=X :=
    Set.ext (fun x ↦ joint_append_mem M.binaryTwists.domain z x)
  rw [eq] at raw
  have points := (count k X r raw dim).2
  rw [M.binaryTwists_rationalDomain p v h w] at points
  have norm := (endpointPhaseSum_le_card ψ (M.singularDomain p v h w) (M.constantPhase d h p l)).trans points
  rw [M.zeroTransform_phaseSum,norm_mul,norm_pow,Complex.norm_natCast]
  let q := residueSize k
  have q0 : 0≤q := Nat.cast_nonneg _
  change q^5*_≤_
  apply (mul_le_mul_of_nonneg_left norm (pow_nonneg q0 5)).trans
  change q^5*(A*q^r)≤max 1 A*q^(5+r)
  rw [pow_add]
  calc
    _ = A*(q^5*q^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg (pow_nonneg q0 5) (pow_nonneg q0 r))

theorem zeroTransform_fifthProfile (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (B p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ M : SixPolarBinaryModel k,M.factor≠0 → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ∃ (E₄ E₆ : Set (Vec (Alg k) 12)) (E₈ : Set (Vec (Alg k) 20)),
        complexity E₄ B ∧ codimAtLeast E₄ 4 ∧ complexity E₆ B ∧ codimAtLeast E₆ 6 ∧
        complexity E₈ B ∧ codimAtLeast E₈ 8 ∧
        ∀ (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2),
          let z := joinedBase p v h w
          let T := ‖M.zeroTransform ψ p l v d h w‖
          T≤C*(residueSize k)^7 ∧ (¬geomGrid E₄ z → T≤C*(residueSize k)^5) ∧
            (¬geomGrid E₆ z → T≤C*(residueSize k)^6) ∧
            (¬geomGrid E₈ (Fin.append z (Fin.append d l)) → T≤C*residueSize k^(13/2:ℝ)) := by
  obtain ⟨b,family⟩ := binaryTwists_size
  obtain ⟨b',p₀,A,pa,twist⟩ := top b
  obtain ⟨s₈,high⟩ := exceptionalTwists_geometry b'
  obtain ⟨s₆,base⟩ := singularDomain_strata
  obtain ⟨D,pd,count⟩ := singularDim_bound
  let C := max A D
  refine ⟨C,max s₆ s₈,p₀,pa.trans_le (le_max_left ..),?_⟩
  intro k _ _ highChar M act ψ nt
  let K := Alg k
  let ι := algebraMap k K
  obtain ⟨E₄,E₆,c₄,d₄,c₆,d₆,profile⟩ := base K M.geometricBinaryModel (M.geometricBinary_activity act)
  obtain ⟨E,cx,cod,save⟩ := twist k highChar 12 5 8 M.binaryTwists ψ nt rfl (family k M) M.binaryTwists_finite 2 (by decide)
  obtain ⟨c₈,d₈⟩ := high k M act E cx cod
  refine ⟨E₄,E₆,M.exceptionalTwists E,c₄.enlarge (le_max_left ..),d₄,c₆.enlarge (le_max_left ..),d₆,
    c₈.enlarge (le_max_right ..),d₈,?_⟩
  intro p l v d h w z T
  let Z := extendVec ι z
  let q := residueSize k
  have one : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  have qp : 0<q := lt_of_lt_of_le zero_lt_one one
  have zread : Z=joinedBase (extendVec ι p) (extendVec ι v) (extendVec ι h) (extendVec ι w) := by
    simp only [Z,z,joinedBase,mapAppend]
  have pr := profile (extendVec ι p) (extendVec ι v) (extendVec ι h) (extendVec ι w)
  rw [←M.binaryTwists_domain,←zread] at pr
  have bound (j : ℕ) (low : dimAtMost (M.binaryTwists.domain Z) j) : T≤C*q^(5+j) :=
    (count k M ψ p l v d h w j low).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qp.le _))
  refine ⟨bound 2 pr.1,fun off ↦ bound 0 (pr.2.1 off),fun off ↦ bound 1 (pr.2.2 off),?_⟩
  intro off
  by_cases low : dimAtMost (M.binaryTwists.domain Z) 1
  · apply (bound 1 low).trans
    apply mul_le_mul_of_nonneg_left _ (le_trans pa.le (le_max_left ..))
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have dim : affineDim (M.binaryTwists.domain Z)=2 := by
    rcases pr.1 with empty | ⟨r,hr,le⟩
    · exact (low (Or.inl empty)).elim
    have eq : r=2 := by
      by_contra ne
      exact low (Or.inr ⟨r,hr,by omega⟩)
    simpa [eq] using hr
  have live : (M.binaryTwists.domain Z).Nonempty := Set.ne_empty_iff_nonempty.mp (fun empty ↦ low (Or.inl empty))
  have outside : extendVec ι (Fin.append d l)∉E Z := by
    intro hit
    apply off
    change extendVec ι (Fin.append z (Fin.append d l))∈M.exceptionalTwists E
    rw [mapAppend]
    change back (Fin.append Z (extendVec ι (Fin.append d l)))∈E (front (Fin.append Z (extendVec ι (Fin.append d l)))) ∧
      front (Fin.append Z (extendVec ι (Fin.append d l)))∈M.surfaceBases
    rw [show front (Fin.append Z (extendVec ι (Fin.append d l)))=Z from funext (Fin.append_left Z (extendVec ι (Fin.append d l)))]
    rw [show back (Fin.append Z (extendVec ι (Fin.append d l)))=extendVec ι (Fin.append d l) from funext (Fin.append_right Z (extendVec ι (Fin.append d l)))]
    exact ⟨hit,live,dim⟩
  have fine := (save z (Fin.append d l) dim).2 outside
  change ‖M.zeroTransform ψ p l v d h w‖≤_
  rw [M.zeroTransform_extensionSum,norm_mul,norm_pow,Complex.norm_natCast]
  change q^5*_≤_
  apply (mul_le_mul_of_nonneg_left fine (pow_nonneg qp.le 5)).trans
  have power : q^5*q^((2:ℝ)-1/2)=q^(13/2:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add qp]
    norm_num
  change q^5*(A*q^((2:ℝ)-1/2))≤C*q^(13/2:ℝ)
  rw [←power,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (mul_nonneg (pow_nonneg qp.le _) (Real.rpow_nonneg qp.le _))

end DimensionGrowth.SixPolarBinaryModel

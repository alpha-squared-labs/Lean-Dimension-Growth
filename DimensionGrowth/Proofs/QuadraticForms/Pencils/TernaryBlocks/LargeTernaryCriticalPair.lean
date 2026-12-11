/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryFrequencyStrata
import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryRegularPair
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryRegularBlockRanks
import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencySupports
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! At widths seven and eight it suffices to exclude degree five and six,
respectively, on a fixed scalar slice.  Both original endpoint conditions
are kept in the estimate. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open RegularTernaryCentre

/-- The normal-frequency parameters obtained by completing the square for
the actual pair of scalars and its original displacement and frequency. -/
@[expose] def largeTernary_pairParameters {k : Type} [Field k] {m : ℕ}
    (F : Poly k (m+3)) (h w : Vec k (m+3)) (a b : k) : Vec k ((m+3)+3) :=
  let σ := a+b
  let r := b/σ
  let f := w+(σ*r*(1-r)) • gradientAt F h
  let y := back (m:=m) (n:=3) h 0
  Fin.append (Fin.append (front (n:=3) f) ![σ,r*y,(r-1)*y]) (back (m:=m) f)

/-- At the two narrow widths the sole possibly critical degree has a joint
bounded-complexity exceptional set. On each fixed nonzero scalar slice
its codimension in the normal frequencies is two or three. The original
two-endpoint term saves a half power outside this set. -/
theorem largeTernary_criticalPairBounds (m i : ℕ) (critical : i=6 ∨ i=5 ∧ Odd m)
    (regular : Claim.regularTernaryCentre referenceEtale := referenceEtale_regularTernaryCentre) :
    ∃ C D p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀<ringChar k → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (F : Poly k (m+3)), F.IsHomogeneous 3 →
      ∀ (M : Mat k m), M.IsSymm → M.det≠0 → ∀ (B : Fin m → Poly k 3), (∀ j,(B j).IsHomogeneous 2) →
      ∀ (c : Poly k 3), c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
      ∃ E : Set (Vec (Alg k) ((m+3)+3)), complexity E D ∧
        (∀ (v : Vec (Alg k) m) (σ a d : Alg k), σ≠0 →
          codimAtLeast {l | Fin.append (Fin.append v ![σ,a,d]) l∈E} (i-3)) ∧
        ∀ (h w : Vec k (m+3)) (a b : k), a+b≠0 →
        let y := fun z : Vec k (m+3) ↦ back (m:=m) z 0
        let term := phaseSum ψ {x | appendMask {z | y z≠0} h x ∧ y (x+(b/(a+b)) • h)≠0}
          (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)
        ∀ t : ℕ, i-1 ≤ t → (t < i → ¬geomGrid E (largeTernary_pairParameters F h w a b)) →
          ‖term‖ ≤ C*residueSize k^(((m:ℝ)+t)/2) := by
  obtain ⟨D,support⟩ := jointPhase_support_fibres m
  obtain ⟨d,ranks⟩ := blockRanks m regular
  obtain ⟨C,p,trace⟩ := extensionSum_of_geometricRank referenceEtale Deligne.referenceEtale_traceAndWeights
    referenceEtale_uniformBetti (max 7 m)
  refine ⟨C,D,max (max 2 p) d,?_⟩
  intro k _ _ _ _ hp ψ nt F hom M sym det B bh c ch model
  let ι := algebraMap k (Alg k)
  let A := (4:k)⁻¹ • M⁻¹
  have base : max 2 p < ringChar k := (le_max_left ..).trans_lt hp
  have odd : ringChar k≠2 := ne_of_gt ((le_max_left ..).trans_lt base)
  have reg := ranks k ((le_max_right ..).trans_lt hp) M sym det B bh c ch ψ nt
  obtain ⟨E,ec,read⟩ := support k odd (A.map ι) (fun j ↦ geometric (B j)) (geometric c)
    (fun j ↦ ((bh j).map ι).totalDegree_le) ((ch.map ι).totalDegree_le) ψ nt i
  refine ⟨E,ec,?_,?_⟩
  · intro v σ a d nz
    have eq : {l | Fin.append (Fin.append v ![σ,a,d]) l ∈ E} =
        {l | referenceEtale.rank (phase (A.map ι) (fun j ↦ geometric (B j)) (geometric c) v σ a d) ψ l i ≠ 0} :=
      Set.ext (read v σ a d nz)
    rw [eq]
    exact (reg v σ a d nz).1 i
  intro h w a b den y term t ht outside
  let σ := a+b
  let r := b/σ
  let f := w+(σ*r*(1-r)) • gradientAt F h
  let v := front (n:=3) f
  let l := back (m:=m) f
  let Z := phase (A.map ι) (fun j ↦ geometric (B j)) (geometric c) (extendVec ι v)
    (ι σ) (ι (r*y h)) (ι ((r-1)*y h))
  have ns : ι σ≠0 := (map_ne_zero ι).mpr den
  have pack {u s : ℕ} (x : Vec k u) (y : Vec k s) :
      extendVec ι (Fin.append x y)=Fin.append (extendVec ι x) (extendVec ι y) := by
    funext j
    cases j using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  have coord : extendVec ι (largeTernary_pairParameters F h w a b)=
      Fin.append (Fin.append (extendVec ι v) ![ι σ,ι (r*y h),ι ((r-1)*y h)]) (extendVec ι l) := by
    change extendVec ι (Fin.append (Fin.append v ![σ,r*y h,(r-1)*y h]) l)=_
    rw [pack,pack]
    congr 2
    funext j
    fin_cases j <;> rfl
  have size := phase_uniformComplexity (A.map ι) (fun j ↦ geometric (B j)) (geometric c)
    (extendVec ι v) _ (ι (r*y h)) (ι ((r-1)*y h)) ns (fun j ↦ ((bh j).map ι).totalDegree_le)
    ((ch.map ι).totalDegree_le)
  have high (s : ℕ) (hs : t<s) : referenceEtale.rank Z ψ (extendVec ι l) s=0 := by
    by_cases eq : s=i
    · subst s
      apply not_ne_iff.mp
      intro nz
      apply outside hs
      change extendVec ι (largeTernary_pairParameters F h w a b)∈E
      rw [coord]
      exact (read _ _ _ _ ns _).mpr nz
    have larger : i < s := by omega
    rcases critical with six | ⟨five,par⟩
    · exact rank_above_six odd _ _ _ _ _ _ _ ns ψ _ s (by omega)
    · by_cases far : 6 < s
      · exact rank_above_six odd _ _ _ _ _ _ _ ns ψ _ s far
      have six : s=6 := by omega
      subst s
      exact (reg _ _ _ _ ns).2 par _
  have bound := (trace k 3 3 Z ψ ((le_max_right ..).trans_lt base) odd
    (phase_ground_definedOver A B c v σ (r*y h) ((r-1)*y h)) size nt k (Algebra.ofId k (Alg k)) l).1 t high
  have sign : ‖(quadraticChar k σ:ℂ)‖=1 := by
    rcases quadraticChar_dichotomy den with h|h <;> rw [h] <;> norm_num
  have gauss : ‖∑ x : Vec k m,ψ (quad M x)‖=residueSize k^((m:ℝ)/2) := by
    simpa only [phaseSum,Set.mem_univ,ite_true,one_mul,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] using
      nonsingularScaledQuadratic_norm ψ nt odd M sym ((Matrix.isUnit_iff_isUnit_det M).mpr det.isUnit) 1 one_ne_zero 0
  dsimp only [term]
  rw [largeTernary_regularPairTrace ψ nt odd hom M sym det B c model h w a b den]
  simp only [norm_mul,AddChar.norm_apply,one_mul,norm_pow,show ‖(quadraticChar k (a+b):ℂ)‖=1 from sign,one_pow,gauss]
  have qp : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  refine (mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg qp.le _)).trans_eq ?_
  rw [show ((m:ℝ)+t)/2=(m:ℝ)/2+t/2 by ring,Real.rpow_add qp]
  ring

end DimensionGrowth

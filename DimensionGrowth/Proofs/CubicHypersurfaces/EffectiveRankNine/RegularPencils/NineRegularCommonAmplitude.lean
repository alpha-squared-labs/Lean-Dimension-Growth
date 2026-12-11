/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularGeometricWeightFive
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularGeometricWeightFive
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedTopRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarProjection
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds
import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightTrace

/-! The four normalized one-pair bounds on precisely the joint parameter
and weight loci used for the scalar-fibre projection. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem geometricPairParameter {k : Type} [Field k] [NeZero (2:k)] (F : Poly k (6+3))
    (h w : Vec k (6+3)) (s : Vec k 2) :
    let η := algebraMap k (Alg k)
    extendVec η (Fin.append ![s 0,s 1,back (m:=6) h 0] (frequencyEquiv F h (s 0) (s 1) w)) =
      pairParameter (geometric F) (extendVec η h) (extendVec η w) (extendVec η s) := by
  intro η
  have grad : gradientAt (geometric F) (extendVec η h)=extendVec η (gradientAt F h) := by
    funext i
    change eval (η ∘ h) (pderiv i (map η F))=η (eval h (pderiv i F))
    rw [pderiv_map,map_eval]
  have shift : extendVec η ((s 0*s 1*(1-s 1)) • gradientAt F h) =
      scalarScale (extendVec η s) • gradientAt (geometric F) (extendVec η h) := by
    rw [grad]
    funext i
    change η ((s 0*s 1*(1-s 1))*gradientAt F h i)=η (s 0)*η (s 1)*(1-η (s 1))*η (gradientAt F h i)
    rw [map_mul,map_mul,map_mul,map_sub,map_one]
  have freq := geometricFrequency F h w (s 0) (s 1)
  change extendVec η _=shiftedFrequency (extendVec η _) _ at freq
  rw [shift] at freq
  funext j
  cases j using Fin.addCases with
  | left j =>
    change η (Fin.append _ _ (j.castAdd 9))=Fin.append _ _ (j.castAdd 9)
    rw [Fin.append_left,Fin.append_left];fin_cases j <;> rfl
  | right j =>
    change η (Fin.append _ _ (j.natAdd 3))=Fin.append _ _ (j.natAdd 3)
    rw [Fin.append_right,Fin.append_right];exact congrFun freq j

theorem commonPair_norm {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) {F : Poly k (6+3)} (hom : F.IsHomogeneous 3)
    (A : Mat k 6) (sym : A.IsSymm) (det : A.det≠0) (B : Fin 6 → Poly k 2) (c : Poly k 3)
    (model : ∀ x t,eval (Fin.append x t) F=t 0*quad A x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c)
    (h w : Vec k (6+3)) (σ ρ : k) (ns : σ≠0) :
    let p := back (m:=6) h 0
    ‖nineRegularScalarPair ψ F h w σ ρ‖=residueSize k*‖extensionSum (scalarFamily A⁻¹ B c)
      (Algebra.ofId k (Alg k)) ψ (Fin.append ![σ,ρ,p] (frequencyEquiv F h σ ρ w))‖ := by
  intro p
  rw [actualPair_norm ψ nt odd hom A sym det B c model h w σ ρ ns,extensionTrace,
    geometricScalarTrace _ ψ A⁻¹ B c σ ρ p ns]
  rfl

/-- The ordinary, weight-four, weight-five and degree-six cases all use
the same original pair and embedded parameter, uniformly in the model. -/
theorem commonPair_amplitudes : ∃ (p₀ : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)]
    [NeZero (3:k)],p₀<ringChar k → ∀ (ψ : AddChar k ℂ) (F : Poly k (6+3)) (A : Mat k 6)
    (B : Fin 6 → Poly k 2) (c : Poly k 3), ψ≠1 → F.IsHomogeneous 3 → A.IsSymm → A.det≠0 →
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=t 0*quad A x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c) →
    ∀ (h w : Vec k (6+3)) (s : Vec k 2),s 0≠0 →
    let η := algebraMap k (Alg k)
    let z := pairParameter (geometric F) (extendVec η h) (extendVec η w) (extendVec η s)
    let Z := scalarFamily A⁻¹ B c
    let N := ‖nineRegularScalarPair ψ F h w (s 0) (s 1)‖
    N≤C*residueSize k^4 ∧
      (referenceEtale.rank Z ψ z 6=0 → N≤C*residueSize k^(7/2:ℝ)) ∧
      (referenceEtale.rank Z ψ z 6=0 → z∉weightFiveSupport Z ψ → N≤C*residueSize k^3) ∧
      (z∉highRankSupport A⁻¹ B c ψ → N≤C*residueSize k^(5/2:ℝ)) := by
  obtain ⟨T,p,amp⟩ := extensionSum_of_geometricRank referenceEtale Deligne.referenceEtale_traceAndWeights
    referenceEtale_uniformBetti 16
  obtain ⟨R,q,betti⟩ := referenceEtale_uniformBetti 16
  let C : ℝ := T+R+1
  refine ⟨2+p+q,C,by dsimp [C];positivity,?_⟩
  intro k _ _ _ _ large ψ F A B c nt hom sym det hb hc model h w s ns η z Z N
  have odd : ringChar k≠2 := by omega
  have size := scalarFamily_bounded A⁻¹ B c hb hc
  have desc := scalarFamily_definedOver A⁻¹ B c
  let j := Algebra.ofId k (Alg k)
  let u := Fin.append ![s 0,s 1,back (m:=6) h 0] (frequencyEquiv F h (s 0) (s 1) w)
  have read : extendVec j.toRingHom u=z := geometricPairParameter F h w s
  have sum := (amp k _ _ Z ψ (by omega) odd desc size nt k j u).1
  have total := betti k _ _ Z ψ (by omega) size nt z
  have cut (i : ℕ) (hi : 6 < i) : referenceEtale.rank Z ψ (extendVec j.toRingHom u) i=0 := read ▸ total.2 i hi
  have cut5 (six : referenceEtale.rank Z ψ z 6=0) (i : ℕ) (hi : 5 < i) : referenceEtale.rank Z ψ (extendVec j.toRingHom u) i=0 := by
    by_cases eq : i=6
    · rw [eq,read];exact six
    · exact cut i (by omega)
  have mult := commonPair_norm ψ nt odd hom A sym det B c model h w (s 0) (s 1) ns
  have Qpos : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  have lift {a E : ℝ} (le : a≤C) (h : ‖extensionSum Z j ψ u‖≤a*residueSize k^E) :
      N≤C*residueSize k^(1+E) := by
    rw [show N=_ from mult,Real.rpow_add Qpos,Real.rpow_one]
    apply le_trans (mul_le_mul_of_nonneg_left h Qpos.le)
    calc
      _ ≤ residueSize k*(C*residueSize k^E) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg Qpos.le _)) Qpos.le
      _ = _ := by ring
  have tc : (T:ℝ)≤C := by dsimp [C];linarith [Nat.cast_nonneg (α:=ℝ) R]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat,show (1+(6:ℝ)/2)=4 by norm_num,Real.rpow_ofNat] using lift tc (sum 6 cut)
  · intro six
    simpa only [Nat.cast_ofNat,show (1+(5:ℝ)/2)=7/2 by norm_num] using lift tc (sum 5 (cut5 six))
  · intro six off
    have base : z∈weightFiveBase Z ψ := by
      refine ⟨?_,six⟩
      rw [←read]
      change η (Fin.append ![s 0,s 1,back (m:=6) h 0] (frequencyEquiv F h (s 0) (s 1) w) ((0:Fin 3).castAdd 9))≠0
      rw [Fin.append_left];exact (map_ne_zero η).mpr ns
    have noWt : referenceEtale.weightRank Z ψ z 5 5=0 := not_ne_iff.mp fun live ↦ off ⟨base,live⟩
    have rates := ((Deligne.referenceEtale_traceAndWeights k _ _ Z ψ odd desc ⟨16,size⟩ nt k j u).1 5).2.2.1 (5:ℤ)
    rw [read,noWt] at rates
    have none := Multiset.card_eq_zero.mp rates.symm
    have err := extensionSum_topWeight_error referenceEtale Deligne.referenceEtale_traceAndWeights Z ψ odd desc
      ⟨16,size⟩ nt j u 5 (cut5 six)
    simp only [Int.cast_ofNat] at none
    rw [topWeightTrace] at err
    simp only [Nat.cast_ofNat] at err
    rw [none,Multiset.sum_zero,mul_zero,zero_sub,norm_neg] at err
    have le : ((∑ i ∈ Finset.range (2*3+1),referenceEtale.rank Z ψ (extendVec j.toRingHom u) i : ℕ):ℝ)≤C := by
      rw [read]
      apply (show ((∑ i ∈ Finset.range (2*3+1),referenceEtale.rank Z ψ z i : ℕ):ℝ)≤R by exact_mod_cast total.1).trans
      dsimp [C];linarith [Nat.cast_nonneg (α:=ℝ) T]
    simpa only [Nat.cast_ofNat,show (1+((5:ℝ)-1)/2)=3 by norm_num,Real.rpow_ofNat] using lift le err
  · intro off
    have zero := highRankSupport_cutoff A⁻¹ B c hb hc odd ψ z off
    simpa only [Nat.cast_ofNat,show (1+(3:ℝ)/2)=5/2 by norm_num] using lift tc (sum 3 (fun i hi ↦ read ▸ zero i hi))

end DimensionGrowth.NineRegular

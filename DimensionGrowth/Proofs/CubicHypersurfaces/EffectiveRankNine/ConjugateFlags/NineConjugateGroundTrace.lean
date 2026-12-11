/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugateWeightStrata
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.MarkedPolynomialFibreTrace
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOriginalScalars
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiGeometricFibres

/-! The last-weight saving from the quadratic marking gives a trace
bound on the original residue field at each physical frequency. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

private theorem nineRegular_domainInfinite {H : Submodule k (Vec k 9)} (dim : finrank k H=8)
    (h : Vec k 9) (ρ : k) :
    let η := algebraMap k (Alg k)
    {x | x∉baseSpace H ∧ x+extendVec η h∉baseSpace H ∧ x+extendVec η (ρ • h)∉baseSpace H}.Infinite := by
  intro η
  let J := baseSpace H
  have proper : J≠⊤ := by
    intro all
    have hd := (baseSpace_finrank H).trans dim
    change finrank (Alg k) J=8 at hd
    rw [all,finrank_top,finrank_fin_fun] at hd
    omega
  obtain ⟨f,nz,sub⟩ := J.exists_le_ker_of_lt_top proper.lt_top
  obtain ⟨e,one⟩ := (LinearMap.surjective_iff_ne_zero.mpr nz) 1
  have ne : e≠0 := by rintro rfl;simp at one
  let h₁ := extendVec η h
  let h₂ := extendVec η (ρ • h)
  let bad : Finset (Alg k) := {0,-f h₁,-f h₂}
  apply Set.infinite_of_injOn_mapsTo (s:=(bad : Set (Alg k))ᶜ) (f:=fun t : Alg k ↦ t • e)
    (smul_left_injective _ ne).injOn _ bad.finite_toSet.infinite_compl
  intro t ht
  have off : t≠0 ∧ t≠ -f h₁ ∧ t≠ -f h₂ := by simpa [bad] using ht
  have value : f (t • e)=t := by rw [map_smul,one,smul_eq_mul,mul_one]
  have miss (x : Vec (Alg k) 9) (n : f x≠0) : x∉J := fun hx ↦ n (sub hx)
  exact ⟨miss _ (by rw [value];exact off.1),miss _ (by rw [map_add,value];exact fun z ↦ off.2.1 (eq_neg_of_add_eq_zero_left z)),
    miss _ (by rw [map_add,value];exact fun z ↦ off.2.2 (eq_neg_of_add_eq_zero_left z))⟩

/-- The dummy geometric marking changes neither the original polynomial
nor its three spatial hyperplane complements. -/
theorem nineMarkedRegularTwists_fibre (F : Poly k 9) (H : Submodule k (Vec k 9))
    (h w : Vec k 9) (σ ρ : k) (α : Alg k) :
    let η := algebraMap k (Alg k)
    let T := nineMarkedRegularTwists F H h σ ρ
    let Ω := T.domain 0
    let P := C ((1-ρ)*σ)*F+C (ρ*σ)*affineTranslate h F+linForm w
    T.family.geometricFibre (Fin.append ![α] (extendVec η w))=polynomialPhase Ω P := by
  intro η T Ω P
  simp only [Phase.geometricFibre,polynomialPhase,geometricPolynomialPhase,Phase.mk.injEq]
  refine ⟨rfl,funext fun _ ↦ funext fun x ↦ ?_,funext fun _ ↦ funext fun x ↦ ?_⟩
  · let u := front (n:=9) (Fin.append ![α] (extendVec η w))
    have coords : Fin.append u x ∘ Fin.natAdd 1=x := funext (Fin.append_right _ _)
    have freq : back (m:=1) (Fin.append ![α] (extendVec η w))=extendVec η w := funext (Fin.append_right _ _)
    change eval (Fin.append u x) (geometric T.phase)+dot (back _) (fun i ↦ eval (Fin.append u x) (geometric (T.outputs i)))=eval x (geometric P)
    simp only [freq,T,nineMarkedRegularTwists,P,geometric,map_rename,eval_rename,coords,map_add,map_mul,
      map_C,map_X,eval_X,eval_C,Fin.append_right,linForm,dot,map_sum,extendVec]
    rfl
  · simp [T,nineMarkedRegularTwists,Twists.family,geometric]

theorem nineMarkedRegularPair_groundSaving : ∃ (C p : ℕ),∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
    ∀ (F : Poly k 9) (H : Submodule k (Vec k 9)), F.IsHomogeneous 3 → finrank k H=8 →
    ∀ (ψ : AddChar k ℂ) (h w : Vec k 9) (σ ρ : k) (α : Alg k) (v : ℕ),ψ≠1 →
    let T := (nineMarkedRegularTwists F H h σ ρ).family
    let w' := extendVec (algebraMap k (Alg k)) w
    (∀ i>v+1,referenceEtale.rank T ψ (Fin.append ![α] w') i=0) →
    w'∉nineConjugateScalarWeightStratum T ψ α (v+1) →
    ‖nineOriginalRegularPair F H ψ h w σ ρ‖≤C*residueSize k^((v:ℝ)/2-2) := by
  obtain ⟨B,bounded⟩ := nineMarkedRegularTwists_size
  obtain ⟨C,p,total⟩ := referenceEtale_uniformBetti B
  refine ⟨C,max p 2,?_⟩
  intro k _ _ large F H hom dim ψ h w σ ρ α v nt T w' cutoff absent
  let η := algebraMap k (Alg k)
  let Z := nineMarkedRegularTwists F H h σ ρ
  let Ω := Z.domain 0
  let P := MvPolynomial.C ((1-ρ)*σ)*F+MvPolynomial.C (ρ*σ)*affineTranslate h F+linForm w
  let z := Fin.append ![α] w'
  have same := nineMarkedRegularTwists_fibre F H h w σ ρ α
  have sz := (bounded k F H hom dim h σ ρ).2.2.2.1
  have desc := (bounded k F H hom dim h σ ρ).2.2.2.2
  have odd : ringChar k≠2 := ne_of_gt ((le_max_right ..).trans_lt large)
  have ground : (polynomialPhase Ω P).definedOver := polynomialPhase_definedOver Ω P (fun τ x ↦ (desc τ 0 x).1)
  have small := T.geometricFibre_bounded sz z
  change T.geometricFibre z=polynomialPhase Ω P at same
  rw [same] at small
  have missing : referenceEtale.weightRank T ψ z (v+1) ((v+1:ℕ):ℤ)=0 :=
    not_ne_iff.mp (fun live ↦ absent ⟨cutoff,live⟩)
  have res := markedPolynomialFibre_allTraces T z Ω P same (nineRegular_domainInfinite dim h ρ)
    sz desc small ground ψ odd nt v cutoff missing k (Algebra.ofId k (Alg k))
  have cap := (total k (1+9) 9 T ψ ((le_max_left ..).trans_lt large) sz nt z).1
  rw [Module.finrank_self,pow_one] at res
  have bound := res.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap : (_:ℝ)≤C)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have mask (x : Vec k 9) : extendVec η x∈baseSpace H ↔ x∈H :=
    SetLike.ext_iff.mp (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) x
  have plus (x u : Vec k 9) : extendVec η x+extendVec η u=extendVec η (x+u) := funext fun j ↦ (η.map_add ..).symm
  have raw : nineOriginalRegularPair F H ψ h w σ ρ=(Fintype.card k:ℂ)⁻¹^2*
      extensionSum (polynomialPhase Ω P) (Algebra.ofId k (Alg k)) ψ 0 := by
    rw [polynomialPhase_ground_sum]
    unfold nineOriginalRegularPair phaseSum
    apply congrArg ((Fintype.card k:ℂ)⁻¹^2*·)
    apply Finset.sum_congr rfl
    intro x _
    have on : geomGrid Ω x ↔ x∉H ∧ x+h∉H ∧ x+ρ • h∉H := by
      change (extendVec η x∉baseSpace H ∧ extendVec η x+extendVec η h∉baseSpace H ∧
        extendVec η x+extendVec η (ρ • h)∉baseSpace H) ↔ _
      rw [plus,plus,mask,mask,mask]
    simp only [on,Set.mem_ofPred_eq,P,map_add,map_mul,eval_C,affineTranslate_eval,linForm,dot,map_sum,eval_X]
    by_cases live : x∉H ∧ x+h∉H ∧ x+ρ • h∉H <;> simp only [live,ite_false]
  rw [raw,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  let q := residueSize k
  have pos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  change q⁻¹^2*_≤C*q^_
  refine (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq ?_
  rw [Real.rpow_sub pos,show q^(2:ℝ)=q^2 by norm_num]
  ring


/-- A single bounded original-frequency stratum for each cohomological
degree, with the normalized original-field bound outside that stratum. -/
theorem nineConjugateRegularPhase_originalBounds : ∃ (C b p : ℕ),∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:Alg k)] [NeZero (3:k)],p<ringChar k → ∃ α : Alg k,
    ∀ (F : Poly k 9) (H : Submodule k (Vec k 9)) (A S : Submodule (Alg k) (Vec (Alg k) 9)),
    F.IsHomogeneous 3 → normalFlag (geometric F) A S (baseSpace H) 6 → finrank (Alg k) S+3=9 →
    nineConjugateSharedRootFlag F H S → ∀ (ψ : AddChar k ℂ) (h : Vec k 9) (σ ρ : k),ψ≠1 → σ≠0 →
    let T := (nineMarkedRegularTwists F H h σ ρ).family
    ∀ v : ℕ, let W := nineConjugateScalarWeightStratum T ψ α (v+1)
      complexity W b ∧ dimAtMost W (27-2*((v+1:ℕ):ℤ)) ∧ ∀ w : Vec k 9,
      let w' := extendVec (algebraMap k (Alg k)) w
      (∀ j>v+1,referenceEtale.rank T ψ (Fin.append ![α] w') j=0) → w'∉W →
        ‖nineOriginalRegularPair F H ψ h w σ ρ‖≤C*residueSize k^((v:ℝ)/2-2) := by
  obtain ⟨b,strata⟩ := nineConjugateRegularPhase_weightStrata
  obtain ⟨C,p,estimate⟩ := nineMarkedRegularPair_groundSaving
  refine ⟨C,b,p,?_⟩
  intro k _ _ _ _ high
  obtain ⟨α,support⟩ := strata k
  refine ⟨α,?_⟩
  intro F H A S hom flag width conj ψ h σ ρ nt ns T v W
  have bounds := support F H A S hom flag width conj ψ h σ ρ nt ns (v+1)
  have hd := flag.2.2.1
  rw [baseSpace_finrank] at hd
  exact ⟨bounds.1,bounds.2,fun w ↦ estimate k high F H hom (by omega) ψ h w σ ρ α v nt⟩

end DimensionGrowth

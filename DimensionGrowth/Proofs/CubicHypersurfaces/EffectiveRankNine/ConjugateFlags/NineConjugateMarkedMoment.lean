/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugateRegularPhase
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.QuadraticParameterMoment
import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightReferenceSeedDetection
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceFrequencySupports

/-! Fourth-moment detection of top weight over the quadratic field of definition of the conjugate
flag, applied to the nine-variable phase before any choice of a tangent frame. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineConjugateRegularPhase_evenMoment {k : Type} [Field k] [Fintype k] [NeZero (2:Alg k)] [NeZero (3:k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k 9)}
    {A S : Submodule (Alg k) (Vec (Alg k) 9)} (flag : normalFlag (geometric F) A S (baseSpace H) 6)
    (width : finrank (Alg k) S+3=9) (res : nineConjugateSharedRootFlag F H S)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h : Vec k 9) (σ ρ : k) (ns : σ≠0)
    {E : Type} [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E] (ι : E →ₐ[k] Alg k)
    (even : Even (finrank k E)) (u : Vec E 1) :
    ∑ w : Vec E 9, ‖extensionSum (nineMarkedRegularTwists F H h σ ρ).family ι ψ (Fin.append u w)‖^4
      ≤ 19*residueSize E^27 := by
  let _ : Algebra E (Alg k) := ι.toRingHom.toAlgebra
  let _ : IsScalarTower k E (Alg k) := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  let _ : NeZero (2:E) := ⟨fun zero ↦ NeZero.ne (2:Alg k) (by simpa only [map_ofNat,map_zero] using congrArg ι zero)⟩
  let _ : NeZero (3:E) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k E)).mpr (NeZero.ne (3:k))⟩
  let j := algebraMap k E
  let P := map j F
  let J := planeFieldExtension E H
  let g := extendVec j h
  let T := (nineMarkedRegularTwists F H h σ ρ).family
  let q := residueSize E
  have pq : q≠0 := (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ)<q).ne'
  have nψ : extendChar (E:=E) ψ≠1 := by
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
    obtain ⟨v,hv⟩ := Algebra.trace_surjective k E a
    refine AddChar.ne_one_iff.mpr ⟨v,?_⟩
    change ψ (Algebra.trace k E v)≠1
    rwa [hv]
  obtain ⟨⟨D,ground⟩,dim,small⟩ := nineConjugateSharedRootFlag_embeddedFlag hom flag width res E even
  have estimate := nineRankSixGround_regularMoment (hom.map j) ground dim small _ nψ g (j σ) (j ρ) ((map_ne_zero j).mpr ns)
  let R (w : Vec E 9) := nineOriginalRegularPair P J (extendChar ψ) g w (j σ) (j ρ)
  have undo (w : Vec E 9) : R w=(Fintype.card E:ℂ)⁻¹^2*extensionSum T ι ψ (Fin.append u w) := by
    rw [nineMarkedRegularTwists_extensionTrace]
    rw [show back (Fin.append u w)=w from funext (Fin.append_right _ _)]
    rfl
  have wt (w : Vec E 9) : ‖extensionSum T ι ψ (Fin.append u w)‖^4=q^8*‖R w‖^4 := by
    rw [undo,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    change _=q^8*(q⁻¹^2*_)^4
    field_simp
  change ∑ w : Vec E 9, ‖extensionSum T ι ψ (Fin.append u w)‖^4 ≤ 19*q^27
  calc
    _ = q^8*(∑ w : Vec E 9,‖R w‖^4) := by simp_rw [wt];rw [Finset.mul_sum]
    _ ≤ q^8*(19*q^19) := mul_le_mul_of_nonneg_left estimate (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by ring

/-- The weight at the last possible cohomological degree on any marked
cut has dimension at most 27 − 2i in the original nine covectors. -/
theorem nineConjugateRegularPhase_weightSupport (H₀ : EtaleData) (detect : Claim.detectTopWeight H₀)
    (d : ℕ) : ∃ b,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)] [NeZero (3:k)],
    ∃ α : Alg k, ∀ (F : Poly k 9) (H : Submodule k (Vec k 9)) (A S : Submodule (Alg k) (Vec (Alg k) 9)),
    F.IsHomogeneous 3 → normalFlag (geometric F) A S (baseSpace H) 6 →
    finrank (Alg k) S+3=9 → nineConjugateSharedRootFlag F H S →
    ∀ (ψ : AddChar k ℂ) (h : Vec k 9) (σ ρ : k),ψ≠1 → σ≠0 →
    let T := (nineMarkedRegularTwists F H h σ ρ).family
    ∀ (V : Set (Vec (Alg k) (1+9))) (i : ℕ), complexity V d →
    (∀ z∈V,front (n:=9) z 0=α) → (∀ z∈V,∀ j>i,H₀.rank T ψ z j=0) →
    let U := {z | z∈V ∧ H₀.weightRank T ψ z i (i:ℤ)≠0}
    dimAtMost U (27-2*(i:ℤ)) ∧ complexity U b := by
  obtain ⟨B,size⟩ := nineMarkedRegularTwists_size
  obtain ⟨b,detect'⟩ := detectTopWeight_onQuadraticParameter H₀ detect (max B d)
  refine ⟨b,?_⟩
  intro k _ _ _ _
  obtain ⟨α,test⟩ := detect' k
  refine ⟨α,?_⟩
  intro F H A S hom flag width res ψ h σ ρ nt ns T V i cx head cutoff U
  have odd : ringChar k≠2 := fun e ↦ NeZero.ne (2:Alg k)
    (@CharP.cast_eq_zero (Alg k) _ 2 (ringChar.of_eq ((Algebra.ringChar_eq k (Alg k)).symm.trans e)))
  have hd := flag.2.2.1
  rw [baseSpace_finrank] at hd
  obtain ⟨_,_,_,sz,desc⟩ := size k F H hom (by omega) h σ ρ
  have inc : B ≤ max B d := le_max_left .. 
  have bounded : T.bounded (max B d) := ⟨sz.1.enlarge inc,sz.2.1.enlarge inc,sz.2.2.1.enlarge inc,sz.2.2.2⟩
  apply test (1+9) 9 T ψ i 27 V ((0:Fin 1).castAdd 9) odd nt bounded desc (cx.enlarge (le_max_right ..)) head cutoff
  refine ⟨19,by norm_num,?_⟩
  intro E _ _ _ _ ι even
  simpa only [zpow_ofNat] using moment_onOneParameter ι V α head (fun z ↦ ‖extensionSum T ι ψ z‖^4)
    (fun _ ↦ by positivity) (19*residueSize E^27) (by unfold residueSize;positivity)
    (nineConjugateRegularPhase_evenMoment hom flag width res ψ nt h σ ρ ns ι even)

theorem nineConjugateRegularPhase_referenceWeightSupport (d : ℕ) : ∃ b,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)] [NeZero (3:k)],
    ∃ α : Alg k, ∀ (F : Poly k 9) (H : Submodule k (Vec k 9)) (A S : Submodule (Alg k) (Vec (Alg k) 9)),
    F.IsHomogeneous 3 → normalFlag (geometric F) A S (baseSpace H) 6 →
    finrank (Alg k) S+3=9 → nineConjugateSharedRootFlag F H S →
    ∀ (ψ : AddChar k ℂ) (h : Vec k 9) (σ ρ : k),ψ≠1 → σ≠0 →
    let T := (nineMarkedRegularTwists F H h σ ρ).family
    ∀ (V : Set (Vec (Alg k) (1+9))) (i : ℕ), complexity V d →
    (∀ z∈V,front (n:=9) z 0=α) → (∀ z∈V,∀ j>i,referenceEtale.rank T ψ z j=0) →
    let U := {z | z∈V ∧ referenceEtale.weightRank T ψ z i (i:ℤ)≠0}
    dimAtMost U (27-2*(i:ℤ)) ∧ complexity U b :=
  nineConjugateRegularPhase_weightSupport referenceEtale (referenceEtale_topWeightDetection
    (geometricRanks_fourierSupport_of_perverseFourier referenceEtaleSeed geometricCoefficientEmbedding Fourier.referenceEtale_fourier)
    Deligne.referenceEtale_traceAndWeights) d

end DimensionGrowth

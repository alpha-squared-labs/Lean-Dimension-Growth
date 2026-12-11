/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistHyperplaneAverage
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistHyperplaneCutLoci
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal

/-! Induction in fibre dimension by averaging the actual sum over all
ground-field hyperplanes. Full sections cost codimension two. Sections
with a full-dimensional phase level cost codimension one. -/
@[expose] public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

def topTwistGroundMask {k : Type} [Field k] {n : ℕ} (S : Set (Vec (Alg k) n)) : Prop :=
  ∀ (σ : Alg k ≃ₐ[k] Alg k) x,extendVec σ.toRingHom x∈S ↔ x∈S

/-- The scalar row in positive dimension d+1 on the original field,
with every geometric phase level required to have smaller dimension. -/
def TopTwistScalarSaving (n b d : ℕ) : Prop :=
  ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ (S : Set (Vec (Alg k) n)) (P : Poly k n),complexity S b → topTwistGroundMask S → P.totalDegree≤b →
    affineDim S=(d+1:ℕ) → (∀ a : Alg k,affineDim {x | x∈S ∧ eval x (geometric P)=a}≠(d+1:ℕ)) →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → ‖topTwistMaskedSum S P ψ‖≤C*(residueSize k^d*Real.sqrt (residueSize k))

private theorem cut_stable {k : Type} [Field k] {n : ℕ} (S : Set (Vec (Alg k) n))
    (stable : topTwistGroundMask S) (v : Vec k (n+1)) :
    topTwistGroundMask (topTwistHyperplaneCut S (extendVec (algebraMap k (Alg k)) v)) := by
  intro σ x
  let z := extendVec (algebraMap k (Alg k)) v
  have eq : dot (front z) (extendVec σ.toRingHom x)=σ (dot (front z) x) := by
    simp [dot,z,front,extendVec]
  change (_∈S ∧ _=_) ↔ (x∈S ∧ _=_)
  rw [stable,eq]
  apply and_congr_right
  intro _
  change σ (dot (front z) x)=z (Fin.last n) ↔ dot (front z) x=z (Fin.last n)
  exact (show σ (dot (front z) x)=z (Fin.last n) ↔ σ (dot (front z) x)=σ (z (Fin.last n)) by rw [show σ (z (Fin.last n))=z (Fin.last n) from σ.commutes _]).trans σ.injective.eq_iff

private theorem dropDimension {K : Type} [Field K] {n d : ℕ} (S : Set (Vec K n))
    (cap : affineDim S≤(d+1:ℕ)) (ne : affineDim S≠(d+1:ℕ)) : dimAtMost S d := by
  rcases dimAtMost_of_affineDim_le S cap with emp|⟨r,eq,le⟩
  · exact Or.inl emp
  have diff : r≠d+1 := fun h ↦ ne (eq.trans (congrArg _ h))
  exact Or.inr ⟨r,eq,by omega⟩

/-- A single inductive step with constants uniform over the residue
field, mask and phase. -/
theorem topTwist_scalarSavingSucc (d : ℕ) (lower : ∀ n b,TopTwistScalarSaving n b d) :
    ∀ n b, TopTwistScalarSaving n b (d+1) := by
  intro N b
  cases N with
  | zero =>
    refine ⟨1,0,zero_lt_one,?_⟩
    intro k _ _ _ S P _ _ _ dim
    have h := (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ 0)
    rw [dim] at h
    have bad : d+1+1≤0 := by exact_mod_cast h
    omega
  | succ n =>
    let N := n+1
    let cost := b+(N+1+1)+b*(N+1+1)
    let B := max b cost
    obtain ⟨L,p,lp,ind⟩ := lower N B
    obtain ⟨A,_,_,full⟩ := topTwist_cutLociComplexity N b b (d+1+1)
    obtain ⟨_,F,_,level⟩ := topTwist_cutLociComplexity N b b (d+1)
    obtain ⟨u,ugrid⟩ := finiteFieldConstructible_count A (N+1)
    obtain ⟨v,vgrid⟩ := finiteFieldConstructible_count F (N+1)
    obtain ⟨g,ggrid⟩ := finiteFieldConstructible_count B N
    let G := |g|
    let H := max G L
    let C := |u| *G+|v| *G+H
    have gp : 0≤G := abs_nonneg _
    have hp : 0<H := lp.trans_le (le_max_right ..)
    have ug : 0≤|u| *G := mul_nonneg (abs_nonneg _) gp
    have vg : 0≤|v| *G := mul_nonneg (abs_nonneg _) gp
    refine ⟨C,p,by dsimp only [C];linarith,?_⟩
    intro k _ _ large S P cs stable deg dim free ψ nt
    let ι := algebraMap k (Alg k)
    let Q := geometric P
    let q := residueSize k
    have qone : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
    have qp : 0<q := zero_lt_one.trans_le qone
    have root := Real.one_le_sqrt.mpr qone
    let U (a : Vec k (N+1)) := topTwistHyperplaneCut S (extendVec ι a)
    let f (a : Vec k (N+1)) := topTwistMaskedSum (U a) P ψ
    let fullCut : Set (Vec (Alg k) (N+1)) := {a | affineDim (topTwistHyperplaneCut S a)=(d+1+1:ℕ)}
    let badLevel := topTwistCutLevels S Q (d+1)
    let fullGrid : Set (Vec k (N+1)) := {a | geomGrid fullCut a}
    let badGrid : Set (Vec k (N+1)) := {a | geomGrid badLevel a}
    have qdeg : Q.totalDegree≤b := (Finset.sup_mono (support_map_subset _ _)).trans deg
    have fd := topTwist_fullCutDimension S (dimAtMost_of_affineDim_le S dim.le) (by omega : 0<d+1+1)
    have bd := topTwist_cutLevelsDimension S Q cs (by omega : 0<d+1)
      (fun t ↦ dropDimension _ ((affineDim_mono (show {x | x∈S ∧ eval x Q=t}⊆S from fun _ h ↦ h.1)).trans_eq dim) (free t))
    have fullCount : (fullGrid.ncard:ℝ) ≤ |u| * q^n := (ugrid k fullCut n (full (Alg k) S Q cs qdeg).1 fd).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg qp.le _))
    have badCount : (badGrid.ncard:ℝ) ≤ |v| * q^N := (vgrid k badLevel N (level (Alg k) S Q cs qdeg).2.1 bd).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg qp.le _))
    have cu (a) : complexity (U a) B := (topTwist_cutComplexity S cs _).enlarge (le_max_right ..)
    have crude (a) (s : ℕ) (cap : dimAtMost (U a) s) : ‖f a‖≤G*q^s :=
      (endpointPhaseSum_le_card ..).trans ((ggrid k (U a) s (cu a) cap).2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg qp.le _)))
    let main := H*(q^d*Real.sqrt q)
    have mp : 0≤main := mul_nonneg hp.le (mul_nonneg (pow_nonneg qp.le _) (Real.sqrt_nonneg _))
    have fpos : 0≤G*q^(d+1+1) := mul_nonneg gp (pow_nonneg qp.le _)
    have bpos : 0≤G*q^(d+1) := mul_nonneg gp (pow_nonneg qp.le _)
    have point (a) : ‖f a‖≤(if a∈fullGrid then G*q^(d+1+1) else 0)+(if a∈badGrid then G*q^(d+1) else 0)+main := by
      have cap := (affineDim_mono (show U a⊆S from fun _ hx ↦ hx.1)).trans_eq dim
      by_cases af : a∈fullGrid
      · have h := crude a (d+1+1) (dimAtMost_of_affineDim_le _ cap)
        simp only [ite_eq_left af]
        split_ifs <;> linarith
      have low := dropDimension (U a) cap af
      simp only [ite_eq_right af,zero_add]
      by_cases bad : a∈badGrid
      · rw [ite_eq_left bad]
        exact (crude a (d+1) low).trans (le_add_of_nonneg_right mp)
      rw [ite_eq_right bad,zero_add]
      by_cases ud : affineDim (U a)=(d+1:ℕ)
      · have avoid (t : Alg k) : affineDim {x | x∈U a ∧ eval x Q=t}≠(d+1:ℕ) := by
          intro eq
          apply bad
          refine ⟨t,?_⟩
          convert eq using 2
          ext x
          change ((x∈S ∧ eval x Q=t) ∧ _) ↔ ((x∈S ∧ _) ∧ eval x Q=t)
          tauto
        exact (ind k large (U a) P (cu a) (cut_stable S stable a) (deg.trans (le_max_left ..)) ud avoid ψ nt).trans
          (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg (pow_nonneg qp.le _) (Real.sqrt_nonneg _)))
      have tiny := dropDimension (U a) (affineDim_le_of_dimAtMost low) ud
      exact (crude a d tiny).trans (mul_le_mul (le_max_left ..)
        (le_mul_of_one_le_right (pow_nonneg qp.le _) root) (pow_nonneg qp.le _) hp.le)
    have sum := topTwist_sumTwoExceptions fullGrid badGrid f _ _ _ point
    have card : (Fintype.card (Vec k (N+1)):ℝ)=q^(N+1) := by simp [Vec,q,residueSize]
    rw [card] at sum
    have norm : q^N*‖topTwistMaskedSum S P ψ‖=‖∑ a,f a‖ := by
      rw [←topTwist_hyperplaneAverage,norm_mul,norm_pow,Complex.norm_natCast]
      rfl
    have small := sum.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right fullCount fpos) (mul_le_mul_of_nonneg_right badCount bpos)) (le_refl _))
    apply le_of_mul_le_mul_left (a:=q^N) _ (pow_pos qp _)
    rw [norm]
    apply small.trans
    have grow₁ := mul_le_mul_of_nonneg_left root (mul_nonneg ug (mul_nonneg (pow_nonneg qp.le N) (pow_nonneg qp.le (d+1))))
    have grow₂ := mul_le_mul_of_nonneg_left root (mul_nonneg vg (mul_nonneg (pow_nonneg qp.le N) (pow_nonneg qp.le (d+1))))
    dsimp only [C,main,N] at *
    simp only [pow_succ,mul_one] at grow₁ grow₂ ⊢
    nlinarith only [grow₁,grow₂]

/-- Scalar half-power cancellation on arbitrary curves suffices in every
positive fibre dimension. -/
theorem topTwist_scalarSaving_of_curves (curves : ∀ n b,TopTwistScalarSaving n b 0) :
    ∀ d n b,TopTwistScalarSaving n b d := by
  intro d
  induction d with
  | zero => exact curves
  | succ d lower => exact topTwist_scalarSavingSucc d lower

end DimensionGrowth

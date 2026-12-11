/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection

/-! Counting original residue-field parameters by the dimension of
their geometric fibre. The incidence and all coordinate changes in the
fibre can be geometric. -/

@[expose] public noncomputable section
namespace DimensionGrowth

def endpointFibreStratum {k : Type} [Field k] {m n : ℕ} (Z : Set (Vec k (m+n))) (d : ℕ) :
    Set (Vec k m) := {y | let T := {x | Fin.append y x ∈ Z}; T.Nonempty ∧ affineDim T = d}

/-- If the entire incidence has dimension at most e, its d-dimensional
nonempty fibres occur over at most C q^(e-d) original parameters. -/
theorem endpointFibreStratum_count (m n b e d : ℕ) (de : d ≤ e) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k] (Z : Set (Vec (Alg k) (m+n))),
      complexity Z b → dimAtMost Z e →
      ({y : Vec k m | geomGrid (endpointFibreStratum Z d) y}.ncard:ℝ) ≤ C*residueSize k^(e-d) := by
  obtain ⟨a,strata⟩ := fibreDimensionStratum_complexity m n b d
  obtain ⟨C,count⟩ := finiteFieldConstructible_count a m
  refine ⟨C,?_⟩
  intro k _ _ Z hb he
  apply (count k _ (e-d) (strata _ Z hb) ?_).2
  cases d with
  | zero =>
    simp only [Nat.sub_zero]
    have projected := coordinateImage_dimAtMost he (Fin.castAdd n (n := m))
    apply dimAtMost_subset (T := (fun z : Vec (Alg k) (m+n) ↦ z ∘ Fin.castAdd n) '' Z) ?_ projected
    rintro y ⟨⟨x,hx⟩,_⟩
    exact ⟨Fin.append y x,hx,funext (Fin.append_left y x)⟩
  | succ d =>
    obtain ⟨_,cover⟩ := largeFibreCover m n b (e-(d+1)) d
    obtain ⟨Y,_,dim,contains⟩ := cover (Alg k) Z hb (by simpa only [Nat.sub_add_cancel de] using he)
    apply dimAtMost_subset (T := Y) ?_ dim
    intro y hy
    apply contains
    intro small
    have le := affineDim_le_of_dimAtMost (d := d) small
    rw [hy.2] at le
    exact (Nat.not_succ_le_self d) (by exact_mod_cast le)

/-- A quadratic slice of size q^(f+d) can be charged to its nonempty
geometric fibre of dimension d. Summing over original (possibly
twisted) residue-field parameters costs at most C q^(f+e). -/
theorem endpointFibreWeightedSum (m n b e f : ℕ) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k] (Z : Set (Vec (Alg k) (m+n)))
      (S : Vec k m → ℂ), complexity Z b → dimAtMost Z e →
      (∀ y, S y ≠ 0 → ∃ d ≤ e, geomGrid (endpointFibreStratum Z d) y ∧
        ‖S y‖ ≤ residueSize k^(f+d)) →
      ‖∑ y, S y‖ ≤ C*residueSize k^(f+e) := by
  classical
  choose C count using fun i : Fin (e+1) ↦ endpointFibreStratum_count m n b e i.val (by omega)
  refine ⟨∑ i,C i,?_⟩
  intro k _ _ Z S hb he active
  let q := residueSize k
  have qpos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let T (i : Fin (e+1)) := {y : Vec k m | geomGrid (endpointFibreStratum Z i.val) y}
  let weight (i : Fin (e+1)) (y : Vec k m) := if y ∈ T i then q^(f+i.val) else 0
  have nn (i y) : 0 ≤ weight i y := by dsimp [weight]; split <;> positivity
  have charge (y : Vec k m) : ‖S y‖ ≤ ∑ i, weight i y := by
    by_cases zero : S y = 0
    · rw [zero,norm_zero]
      exact Finset.sum_nonneg (fun i _ ↦ nn i y)
    obtain ⟨d,hd,which,amp⟩ := active y zero
    let i : Fin (e+1) := ⟨d,by omega⟩
    have on : y ∈ T i := which
    exact amp.trans ((show weight i y = q^(f+d) from ite_eq_left on) ▸
      (Finset.single_le_sum (f := fun i ↦ weight i y) (fun i _ ↦ nn i y) (Finset.mem_univ i)))
  apply (norm_sum_le ..).trans ((Finset.sum_le_sum (fun y _ ↦ charge y)).trans ?_)
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have total : ∑ y, weight i y = ((T i).ncard:ℝ)*q^(f+i.val) := by
    simp only [weight,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have eq : Finset.univ.filter (fun y ↦ y ∈ T i) = (Set.toFinite (T i)).toFinset := by ext; simp [T]
    rw [eq,Set.ncard_eq_toFinset_card]
  rw [total]
  have bound := mul_le_mul_of_nonneg_right (count i k Z hb he) (pow_nonneg qpos.le (f+i.val))
  change (T i).ncard*q^(f+i.val) ≤ C i*q^(e-i.val)*q^(f+i.val) at bound
  rwa [mul_assoc,←pow_add,show (e-i.val)+(f+i.val) = f+e by omega] at bound

end DimensionGrowth

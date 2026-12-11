/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseRatioFrequencySupport

/-! Passing from the three fixed cube classes to constructible rows in the
sixteen original displacement and frequency coordinates of the count with a plane in the base. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The inverse in the marked displacement costs a single equation. The
cube scale adds one parameter. Supports of all three cube classes can then
be united with a complexity bound independent of the characteristic. -/
theorem ratioJointRows (n m b : ℕ) (small : m≤3) (space : m+3≤n) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (Y : Dual k (Vec k n))
      (Z : Vec k n →ₗ[k] Vec k m) (t : Fin 3 → k) (A : ℝ) (tab : List (ℝ × ℕ))
      (fixed : Fin 3 → Vec k (m+1) → ℂ) (v : Vec k (n+n) → ℂ),
      F.IsHomogeneous 3 → 0≤A → (∀ a∈tab,a.2≤m+1) → (∀ i,rows (fixed i) tab b A) →
      (∀ x, v x=0 ∨ ∃ (h w : Vec k n) (l : Vec k m) (κ s : k) (i : Fin 3),
        x=Fin.append h w ∧ Y h≠0 ∧
        (∀ z,dot w z = -(t i*s^3)*dot (gradientAt F h) z+
          ((κ+(t i*s^3)*eval h F-s*dot l (Z h))/(Y h))*Y z+s*dot l (Z z)) ∧
        ‖v x‖=residueSize k^(n-3-m)*‖fixed i (Fin.snoc l κ)‖) →
      rows v ((0,0)::tab.map (fun a ↦ (a.1+(n-3-m:ℕ),(n-2-m)+a.2))) B A := by
  classical
  obtain ⟨D,images⟩ := ratioFrequencySupport n m b (by omega)
  let B := (n+n)+3*D
  refine ⟨B,?_⟩
  intro k _ _ F Y Z t A tab fixed v hom pos cap known cover
  choose S props find using known
  let lift (a : ℝ × ℕ) : ℝ × ℕ := (a.1+(n-3-m:ℕ),(n-2-m)+a.2)
  let lower (c : ℝ × ℕ) : ℝ × ℕ := (c.1-(n-3-m:ℕ),c.2-(n-2-m))
  have left (a) : lower (lift a)=a := by ext <;> simp [lower,lift]
  have live (a) : lift a≠(0,0) := fun eq ↦ by
    have num := congrArg Prod.snd eq
    change (n-2-m)+a.2=0 at num
    omega
  have cell (a : {a // a∈tab}) (i : Fin 3) := by
    have c := props i a.val a.property
    have dim : dimAtMost (S i a.val) (m+1-a.val.2:ℕ) := by
      rcases c.2 with e|⟨_,d⟩
      · exact Or.inl e
      · exact dimAtMost_of_affineDim_le _ d
    exact images k F Y Z (t i) (m+1-a.val.2) (S i a.val) hom (by omega) c.1 dim
  choose V cv dv inside using cell
  let joined (a : {a // a∈tab}) := ⋃ i,V a i
  let support (c : ℝ × ℕ) : Set (Vec (Alg k) (n+n)) :=
    if c=(0,0) then Set.univ else if ha : lower c∈tab then joined ⟨lower c,ha⟩ else ∅
  have pull (a : {a // a∈tab}) : support (lift a.val)=joined a := by
    simp [support,live,left,a.property]
  refine ⟨support,?_,?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · simp only [support,ite_eq_left rfl]
      let chart : Chart (Alg k) (n+n) := ⟨[],[]⟩
      refine ⟨⟨by dsimp [B]; omega,[chart],by simp only [List.length_singleton];dsimp [B];omega,by simp [chart,Chart.bounded],
        by simp [chart,Chart.carrier]⟩,Or.inr ⟨Nat.zero_le _,?_⟩⟩
      exact (affineDim_univ (n+n)).le
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
      change complexity (support (lift a)) B ∧ codimAtLeast (support (lift a)) (lift a).2
      rw [pull ⟨a,ha⟩]
      have dj : n-1-(m+1-a.2)=(lift a).2 := by have := cap a ha;dsimp [lift];omega
      have dim (i) : dimAtMost (V ⟨a,ha⟩ i) ((n+n)-(lift a).2:ℕ) := by
        have co := dv ⟨a,ha⟩ i
        rw [dj] at co
        rcases co with e|⟨_,d⟩
        · exact Or.inl e
        · exact dimAtMost_of_affineDim_le _ d
      exact ⟨complexity_iUnion_fin _ (cv ⟨a,ha⟩),Or.inr ⟨by omega,
        affineDim_le_of_dimAtMost (dimAtMost_iUnion_fin _ dim)⟩⟩
  · intro x
    rcases cover x with zero|⟨h,w,l,κ,s,i,rfl,nonz,coords,amplitude⟩
    · refine ⟨(0,0),List.mem_cons_self,by simp [support],?_⟩
      simpa [zero] using pos
    · obtain ⟨a,ha,hit,bd⟩ := find i (Fin.snoc l κ)
      refine ⟨lift a,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩),?_,?_⟩
      · rw [pull ⟨a,ha⟩]
        exact Set.mem_iUnion.mpr ⟨i,inside ⟨a,ha⟩ i h w l κ s nonz hit coords⟩
      · have positive : 0<residueSize k := by unfold residueSize; exact_mod_cast Fintype.card_pos (α:=k)
        rw [amplitude]
        change _≤A*residueSize k^(a.1+((n-3-m:ℕ):ℝ))
        rw [Real.rpow_add positive,Real.rpow_natCast]
        exact (mul_le_mul_of_nonneg_left bd (pow_nonneg positive.le _)).trans_eq (by ring)

theorem planeBase_ratioJointRows (m b : ℕ) (small : m≤3) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8) (Y : Dual k (Vec k 8))
      (Z : Vec k 8 →ₗ[k] Vec k m) (t : Fin 3 → k) (A : ℝ) (tab : List (ℝ × ℕ))
      (fixed : Fin 3 → Vec k (m+1) → ℂ) (v : Vec k 16 → ℂ),
      F.IsHomogeneous 3 → 0≤A → (∀ a∈tab,a.2≤m+1) → (∀ i,rows (fixed i) tab b A) →
      (∀ x, v x=0 ∨ ∃ (h w : Vec k 8) (l : Vec k m) (κ s : k) (i : Fin 3),
        x=Fin.append h w ∧ Y h≠0 ∧
        (∀ z,dot w z = -(t i*s^3)*dot (gradientAt F h) z+
          ((κ+(t i*s^3)*eval h F-s*dot l (Z h))/(Y h))*Y z+s*dot l (Z z)) ∧
        ‖v x‖=residueSize k^(5-m)*‖fixed i (Fin.snoc l κ)‖) →
      rows v ((0,0)::tab.map (fun a ↦ (a.1+(5-m:ℕ),(6-m)+a.2))) B A :=
  ratioJointRows 8 m b small (by omega)

end DimensionGrowth

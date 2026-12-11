/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierGenericFiniteRankStrata
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericMonicChart

/-! Generic point tests for bounded constructible loci. On any irreducible
parameter component, one polynomial of bounded degree cuts out all failures
of the selected generic condition. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] {p b : ℕ}
private theorem degreeTests (L : List (Poly K p)) (h : ∀ f ∈ L, f.totalDegree ≤ b) :
    L.prod.totalDegree ≤ L.length*b := by
  induction L with
  | nil => simp
  | cons f L ih =>
    rw [List.prod_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact (totalDegree_mul _ _).trans (by
      have head := h f (List.mem_cons_self ..)
      have tail := ih (fun g hg ↦ h g (List.mem_cons_of_mem _ hg))
      omega)

variable (C : Set (Vec K p)) [(vanishingIdeal K C).IsPrime]
local notation "I" => vanishingIdeal K C
/-- On an irreducible component a basic chart either contains the principal
open given by its inequations or its intersection lies in one proper cut. -/
private theorem chartAlternative (Q : Chart K p) (bound : Q.bounded b) :
    (∃ D : Poly K p, D ∉ (I) ∧ D.totalDegree ≤ b*b ∧
      ∀ z ∈ C, eval z D ≠ 0 → z ∈ Q.carrier) ∨
    ∃ h : Poly K p, h ∉ (I) ∧ ∀ z ∈ C, z ∈ Q.carrier → eval z h = 0 := by
  classical
  by_cases meets : (C ∩ Q.carrier).Nonempty
  · obtain ⟨x,xc,xq⟩ := meets
    by_cases off : ∃ f ∈ Q.equations, f ∉ (I)
    · obtain ⟨f,hf,out⟩ := off
      exact Or.inr ⟨f,out,fun _ _ hz ↦ hz.1 f hf⟩
    · push Not at off
      have tests (z : Vec K p) : eval z Q.inequations.prod ≠ 0 ↔ ∀ f ∈ Q.inequations, eval z f ≠ 0 := by
        rw [map_list_prod,ne_eq,List.prod_eq_zero_iff]; simp
      have cap := degreeTests Q.inequations (fun f hf ↦ bound.2 f (List.mem_append_right _ hf))
      have length : Q.inequations.length ≤ b := (Nat.le_add_left ..).trans bound.1
      exact Or.inl ⟨_,fun mem ↦ (tests x).mpr xq.2 (mem x xc),cap.trans (Nat.mul_le_mul_right b length),
        fun z zc nz ↦ ⟨fun f hf ↦ off f hf z zc,(tests z).mp nz⟩⟩
  · exact Or.inr ⟨1,Ideal.one_notMem _,fun z zc zq ↦ (meets ⟨z,zc,zq⟩).elim⟩

/-- A finite list of bounded constructible level sets which covers a dense
part of an irreducible component has one level containing a principal open
on that component. Its equation has degree at most the square of the
per-level budget, independently of the number of levels. -/
theorem denseLevel_principalCut {ι : Type} [Finite ι] (levels : ι → Set (Vec K p))
    (bound : ∀ i, complexity (levels i) b)
    (dense : ∀ H : Poly K p, H ∉ (I) → ∃ z ∈ C, eval z H ≠ 0 ∧ ∃ i, z ∈ levels i) :
    ∃ (i : ι) (D : Poly K p), D ∉ (I) ∧ D.totalDegree ≤ b*b ∧
      ∀ z ∈ C, eval z D ≠ 0 → z ∈ levels i := by
  classical
  let _ := Fintype.ofFinite ι
  choose charts len bounded coverage using fun i ↦ (bound i).2
  let Rows := (i : ι) × Fin (charts i).length
  let row (j : Rows) := (charts j.1).get j.2
  have good (j : Rows) := chartAlternative C (row j) (bounded _ _ (List.get_mem ..))
  by_contra failure
  have bad (j : Rows) : ∃ h : Poly K p, h ∉ (I) ∧ ∀ z∈C, z ∈ (row j).carrier → eval z h = 0 := by
    apply (good j).resolve_left
    rintro ⟨D,nz,degree,inside⟩
    apply failure
    refine ⟨j.1,D,nz,degree,fun z zc goodD ↦ ?_⟩
    rw [coverage]
    exact ⟨row j,List.get_mem ..,inside z zc goodD⟩
  choose h nz zero using bad
  let H := ∏ j : Rows, h j
  have nH : H ∉ (I) := by simpa [H,Ideal.IsPrime.prod_mem_iff] using fun j ↦ nz j
  obtain ⟨z,zc,non,i,inside⟩ := dense H nH
  rw [coverage] at inside
  obtain ⟨Q,mQ,zQ⟩ := inside
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp mQ
  rw [show H = _ from rfl,map_prod] at non
  exact (Finset.prod_ne_zero_iff.mp non (⟨i,a⟩ : Rows) (Finset.mem_univ _)) (zero ⟨i,a⟩ z zc zQ)

omit [(vanishingIdeal K C).IsPrime] in
/-- The ambient dense chart itself has a bounded one-inequation presentation. -/
theorem principalCut_complexity (D : Poly K p) (deg : D.totalDegree ≤ b) :
    complexity {z | eval z D ≠ 0} (p+(b+1)+1) := by
  let Q : Chart K p := ⟨[],[D]⟩
  have bound : Q.bounded (b+1) := by
    refine ⟨by simp [Q],?_⟩
    intro f hf
    have eq : f=D := by simpa [Q] using hf
    exact eq ▸ deg.trans (Nat.le_succ b)
  simpa [Q,Chart.carrier] using Chart.complexity_carrier bound

/-- Intersecting an irreducible component with its proper exceptional
hypersurface loses at least one in dimension, including dimension zero. -/
theorem principalCut_dimension {d : ℕ} (dim : affineDim C = d)
    {D : Poly K p} (nz : D ∉ (I)) {Z : Set (Vec K p)} (sub : Z ⊆ C) (die : D ∈ vanishingIdeal K Z) :
    dimAtMost Z ((d:ℤ)-1) := by
  have incl : (I) ≤ vanishingIdeal K Z := vanishingIdeal_anti_mono sub
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor incl)
    (Ideal.Quotient.factor_surjective _)
    (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk (I) D ≠ 0 from
      fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp h)))
    (show Ideal.Quotient.factor incl (Ideal.Quotient.mk (I) D) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr die)
  change affineDim Z + 1 ≤ affineDim C at drop
  have upper : affineDim Z ≤ affineDim C := affineDim_mono sub
  rcases dimAtMost_of_affineDim_le Z (upper.trans_eq dim) with empty | ⟨e,eq,_⟩
  · exact Or.inl empty
  · rw [eq,dim] at drop
    have h : e+1 ≤ d := by exact_mod_cast drop
    exact Or.inr ⟨e,eq,by omega⟩

section Fibres
open EllipticArtinSchreier
/-- In a bounded constructible phase family a single bounded hypersurface
on any irreducible parameter component separates its generic fibre type.
On the finite branch it simultaneously cuts out every jump in all degrees
for every additive character and leaves a fixed number of geometric points. -/
theorem geometricRanks_genericFibreCut (base : EtaleData) (ι : Coeff →+* ℂ) (b : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n),
      ringChar k ≠ 2 → A.bounded b → ∀ (C : Set (Vec (Alg k) p)), (vanishingIdeal (Alg k) C).IsPrime →
      ∀ e : ℕ, affineDim C = e → ∃ D : Poly (Alg k) p,
        D ∉ vanishingIdeal (Alg k) C ∧ D.totalDegree ≤ N ∧ complexity {z | eval z D ≠ 0} N ∧
        dimAtMost (C \ {z | eval z D ≠ 0}) ((e:ℤ)-1) ∧
        ((∀ z ∈ C, eval z D ≠ 0 → (A.domain z).Infinite) ∨
          ∃ t ≤ N, ∀ z ∈ C, eval z D ≠ 0 → (A.domain z).Finite ∧ (A.domain z).ncard=t ∧
            ∀ (ψ : AddChar k ℂ) (i : ℕ), (base.withGeometricRanks ι).rank A ψ z i = if i=0 then t else 0) := by
  classical
  obtain ⟨B,uniform⟩ := geometricRanks_uniformFiniteStrata base ι b
  refine ⟨b+B+B*B+2,fun k _ _ p n A odd size C prime e dim ↦ ?_⟩
  obtain ⟨d,hd,inf,finite,ranks⟩ := uniform k p n A odd size
  let T : Option (Fin (d+1)) → Set (Vec (Alg k) p)
    | none => {z | (A.domain z).Infinite}
    | some i => {z | (A.domain z).Finite ∧ (A.domain z).ncard=i.val}
  have cap (j) : complexity (T j) B := by
    cases j with
    | none => exact inf
    | some j => exact finite j.val (by omega)
  have dense (F : Poly (Alg k) p) (outside : F ∉ vanishingIdeal (Alg k) C) :
      ∃ z ∈ C, eval z F ≠ 0 ∧ ∃ j, z∈T j := by
    change ¬ (∀ z∈C, eval z F=0) at outside
    push Not at outside
    obtain ⟨z,hz,nz⟩ := outside
    refine ⟨z,hz,nz,?_⟩
    by_cases h : (A.domain z).Finite
    · exact ⟨some ⟨_,Nat.lt_succ_of_le (ranks z h).1⟩,h,rfl⟩
    · exact ⟨none,h⟩
  obtain ⟨j,D,nz,degree,sub⟩ := denseLevel_principalCut C T cap dense
  have arity := size.1.1
  refine ⟨D,nz,degree.trans (by omega),(principalCut_complexity D degree).enlarge (by omega),
    principalCut_dimension C dim nz Set.sdiff_subset (fun z hz ↦ not_ne_iff.mp hz.2),?_⟩
  cases j with
  | none => exact Or.inl sub
  | some j =>
    refine Or.inr ⟨j.val,by omega,fun z zc good ↦ ?_⟩
    obtain ⟨fin,count⟩ := sub z zc good
    exact ⟨fin,count,fun ψ i ↦ by rw [(ranks z fin).2 ψ i,count]⟩

/-- On a generically finite component the exact finite point-count locus
is a bounded global piece for the ordinary stalk ranks. Its complement on
the component lies in one uniformly bounded hypersurface. No rank or
boundary-degree hypothesis is imposed on this fibre family. -/
theorem geometricRanks_finiteGenericPiece (base : EtaleData) (ι : Coeff →+* ℂ) (b : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n),
      ringChar k ≠ 2 → A.bounded b → ∀ (C : Set (Vec (Alg k) p)), (vanishingIdeal (Alg k) C).IsPrime →
      (∀ H : Poly (Alg k) p, H ∉ vanishingIdeal (Alg k) C →
        ∃ z ∈ C, eval z H ≠ 0 ∧ (A.domain z).Finite) →
      ∀ e : ℕ, affineDim C = e → ∃ (t : ℕ) (U : Set (Vec (Alg k) p)) (D : Poly (Alg k) p),
        t ≤ N ∧ complexity U N ∧ D ∉ vanishingIdeal (Alg k) C ∧ D.totalDegree ≤ N ∧
        C \ U ⊆ {z | eval z D = 0} ∧ dimAtMost (C \ U) ((e:ℤ)-1) ∧
        ∀ z ∈ U, (A.domain z).Finite ∧ (A.domain z).ncard=t ∧
          ∀ (ψ : AddChar k ℂ) i, (base.withGeometricRanks ι).rank A ψ z i = if i=0 then t else 0 := by
  classical
  obtain ⟨B,uniform⟩ := geometricRanks_uniformFiniteStrata base ι b
  refine ⟨max B (B*B),fun k _ _ p n A odd size C prime dense e dim ↦ ?_⟩
  obtain ⟨d,hd,_,fin,ranks⟩ := uniform k p n A odd size
  let T (t : Fin (d+1)) := {z | (A.domain z).Finite ∧ (A.domain z).ncard=t.val}
  have cover (H : Poly (Alg k) p) (nz : H∉vanishingIdeal (Alg k) C) :
      ∃ z∈C, eval z H ≠ 0 ∧ ∃ t, z∈T t := by
    obtain ⟨z,zc,hz,hf⟩ := dense H nz
    exact ⟨z,zc,hz,⟨_,Nat.lt_succ_of_le (ranks z hf).1⟩,hf,rfl⟩
  obtain ⟨t,D,nz,deg,inside⟩ := denseLevel_principalCut C T (fun i ↦ fin i (by omega)) cover
  have cut : C \ T t ⊆ {z | eval z D=0} := by
    intro z hz
    exact not_ne_iff.mp (fun good ↦ hz.2 (inside z hz.1 good))
  refine ⟨t,T t,D,((Nat.le_of_lt_succ t.isLt).trans hd).trans (le_max_left ..),
    (fin t (by omega)).enlarge (le_max_left ..),nz,deg.trans (le_max_right ..),cut,
    principalCut_dimension C dim nz Set.sdiff_subset (fun _ hz ↦ cut hz),?_⟩
  exact fun z hz ↦ ⟨hz.1,hz.2,fun ψ i ↦ by rw [(ranks z hz.1).2 ψ i,hz.2]⟩

end Fibres
end DimensionGrowth.Fourier

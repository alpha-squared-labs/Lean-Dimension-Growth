/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceTangentTests
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TangentQuadricSections
import Mathlib.Algebra.MvPolynomial.Funext

/-! Dimension of a chart of vector subspaces from its marked-point
incidences. The marked point can be restricted to a prescribed nonempty
open in the pivot coordinates. In each incidence fibre all the members
lie in one tangent space of rank at most the dimension of the sweep. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- It suffices to test the pivot-coordinate basis for inclusion of the
entire chart space in a fixed submodule. -/
theorem chartRange_le_of_basis {r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s))
    (L : Submodule k (Vec k n)) (rows : ∀ i, chartSectionMap e W (Pi.basisFun k (Fin r) i) ∈ L) :
    LinearMap.range (chartSectionMap e W) ≤ L := by
  have le : Submodule.span k (Set.range (Pi.basisFun k (Fin r))) ≤ L.comap (chartSectionMap e W) :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact rows i)
  rw [Basis.span_eq] at le
  rintro _ ⟨v,rfl⟩
  exact le (Submodule.mem_top (x := v))

private abbrev ProjectionIndex (d n : ℕ) := Fin (d+1) → Fin n
private abbrev TangentData (k : Type) [Field k] (d n : ℕ) := ProjectionIndex d n → Poly k (d+1) × Fin (d+1)

private def tangentIncidence {r s n d : ℕ} (U : Chart k ((r+1)*s)) (e : Fin (r+1) ⊕ Fin s ≃ Fin n)
    (H : Poly k (r+1)) (t : TangentData k d n) : Chart k ((r+1)*s+n) :=
  let eqn (p : ProjectionIndex d n × Fin (r+1)) :=
    ∑ j : Fin (d+1), sectionTestCoords e (Pi.basisFun k (Fin (r+1)) p.2) (p.1 j) *
      rename (Fin.natAdd ((r+1)*s) ∘ p.1) (pderiv j (t p.1).1)
  let ne (a : ProjectionIndex d n) := rename (Fin.natAdd ((r+1)*s) ∘ a) (pderiv (t a).2 (t a).1)
  let mark := rename (Fin.natAdd ((r+1)*s) ∘ (e ∘ Sum.inl)) H
  ((U.pullCoordinates (Fin.castAdd n)).meet (pointIncidenceChart e (Fin.castAdd n) (Fin.natAdd ((r+1)*s)))).meet
    ⟨Finset.univ.toList.map eqn,mark :: Finset.univ.toList.map ne⟩

private theorem tangentIncidence_mem {r s n d : ℕ} (U : Chart k ((r+1)*s)) (e : Fin (r+1) ⊕ Fin s ≃ Fin n)
    (H : Poly k (r+1)) (t : TangentData k d n) (W : Vec k ((r+1)*s)) (y : Vec k n) :
    Fin.append W y ∈ (tangentIncidence U e H t).carrier ↔
      (W ∈ U.carrier ∧ y ∈ chartSection e W) ∧
      (∀ (a : ProjectionIndex d n) (i : Fin (r+1)), dot ((chartSectionMap e W (Pi.basisFun k (Fin (r+1)) i)) ∘ a)
        (gradientAt (t a).1 (y ∘ a)) = 0) ∧ eval (y ∘ (e ∘ Sum.inl)) H ≠ 0 ∧
      ∀ a, eval (y ∘ a) (pderiv (t a).2 (t a).1) ≠ 0 := by
  have left : Fin.append W y ∘ Fin.castAdd n = W := funext (Fin.append_left W y)
  have right : Fin.append W y ∘ Fin.natAdd ((r+1)*s) = y := funext (Fin.append_right W y)
  rw [tangentIncidence,Chart.meet_mem,Chart.meet_mem,Chart.pullCoordinates_mem,pointIncidenceChart_mem,left,right]
  simp only [Chart.carrier,List.forall_mem_map,List.forall_mem_cons,Set.mem_ofPred_eq,Finset.mem_toList,
    Finset.mem_univ,true_implies,map_sum,map_mul,eval_rename,← Function.comp_assoc,right,Prod.forall,dot,
    gradientAt,Function.comp_apply,testCoords_value e W y]

/-- Specializing the vector coordinates of an incidence leaves a chart in the original matrix entries. -/
theorem fixedTailChart {m n : ℕ} (I : Chart k (m+n)) (y : Vec k n) :
    ∃ V : Chart k m, ∀ W, W ∈ V.carrier ↔ Fin.append W y ∈ I.carrier := by
  let f : Fin (m+n) → Poly k m := Fin.append X (C ∘ y)
  refine ⟨⟨I.equations.map (aeval f),I.inequations.map (aeval f)⟩,?_⟩
  intro W
  have ev (g : Poly k (m+n)) : eval W (aeval f g) = eval (Fin.append W y) g := by
    change aeval (R := k) W (aeval f g) = _
    rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    apply congrArg (fun v ↦ eval v g)
    funext i
    cases i using Fin.addCases <;> simp [f]
  simp only [Chart.carrier,List.forall_mem_map,Set.mem_ofPred_eq,ev]

/-- Mark a point in each member of a sweep of affine dimension at most d.
The open condition H uses the r+1 free pivot coordinates. If every chart
of members through such a point in a common space of rank at most d has
dimension at most h, the original chart has dimension at most t whenever
d+h ≤ t+(r+1). -/
theorem markedSubspaceChart_dimension [IsAlgClosed k] [CharZero k] {r s n d h t : ℕ}
    (U : Chart k ((r+1)*s)) (e : Fin (r+1) ⊕ Fin s ≃ Fin n) (Z : Set (Vec k n)) (dim : dimAtMost Z d)
    (sweep : ∀ W ∈ U.carrier, chartSection e W ⊆ Z) (H : Poly k (r+1)) (hn : H ≠ 0)
    (budget : d+h ≤ t+(r+1))
    (fibres : ∀ (y : Vec k n), eval (y ∘ (e ∘ Sum.inl)) H ≠ 0 →
      ∀ (L : Submodule k (Vec k n)), finrank k L ≤ d → ∀ V : Chart k ((r+1)*s),
      (∀ W ∈ V.carrier, W ∈ U.carrier ∧ y ∈ chartSection e W ∧ LinearMap.range (chartSectionMap e W) ≤ L) →
      dimAtMost V.carrier h) : dimAtMost U.carrier t := by
  classical
  have incidenceBound (u : TangentData k d n) : dimAtMost (tangentIncidence U e H u).carrier ((d+h:ℕ):ℤ) := by
    let I := tangentIncidence U e H u
    obtain ⟨b,hb⟩ := I.exists_bound
    apply incidence_dimension_over_tail I.carrier ⟨_,Chart.complexity_carrier hb⟩ Z dim
    · intro z hz
      have hz' := (tangentIncidence_mem U e H u (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd ((r+1)*s))).mp
        (Fin.append_castAdd_natAdd.symm ▸ hz)
      exact sweep _ hz'.1.1 hz'.1.2
    intro y
    obtain ⟨V,specialize⟩ := fixedTailChart I y
    rw [show {W | Fin.append W y ∈ I.carrier} = V.carrier from Set.ext fun W ↦ (specialize W).symm]
    rcases V.carrier.eq_empty_or_nonempty with empty | ⟨W,hW⟩
    · exact Or.inl empty
    have mem (W) (hW : W ∈ V.carrier) := (tangentIncidence_mem U e H u W y).mp ((specialize W).mp hW)
    let g (a : ProjectionIndex d n) := gradientAt (u a).1 (y ∘ a)
    have rank := coordinateTangent_rank g fun a eq ↦ (mem W hW).2.2.2 a (congrFun eq (u a).2)
    apply fibres y (mem W hW).2.2.1 (coordinateTangent g) rank V
    intro W hW
    exact ⟨(mem W hW).1.1,(mem W hW).1.2,chartRange_le_of_basis e W _ (fun i a ↦ (mem W hW).2.1 a i)⟩
  choose Q nz relation using fun a : ProjectionIndex d n ↦
    coordinate_equation_of_dimension Z dim (Nat.lt_succ_self d) a
  choose T tests using fun a : ProjectionIndex d n ↦ finiteTangentTests (Q a) (nz a)
  let A := (a : ProjectionIndex d n) → T a
  let order := (Fintype.equivFin A).symm
  let incidence (i : Fin (Fintype.card A)) := tangentIncidence U e H (fun a ↦ (order i a).val)
  let family (i : Fin (Fintype.card A)) := largeFibreLocus (m := (r+1)*s) (n := n) (incidence i).carrier r
  have each (i) : dimAtMost (family i) t := by
    obtain ⟨b,hb⟩ := (incidence i).exists_bound
    obtain ⟨_,large⟩ := largeFibreCover ((r+1)*s) n ((r+1)*s+n+b+1) t r
    have upper := affineDim_le_of_dimAtMost (incidenceBound (fun a ↦ (order i a).val))
    obtain ⟨Y,_,dY,sub⟩ := large k _ (Chart.complexity_carrier hb)
      (dimAtMost_of_affineDim_le _ (upper.trans (by exact_mod_cast budget)))
    exact dimAtMost_subset sub dY
  apply dimAtMost_subset (T := ⋃ i, family i) _ (dimAtMost_iUnion_fin family each)
  intro W hW
  let J := chartSectionMap e W
  let V := LinearMap.range J
  have inc (v) (hv : v ∈ V) := (chartSectionMap_range e W).le hv
  have pick (a : ProjectionIndex d n) : ∃ t ∈ T a, (∀ z ∈ V, eval (z ∘ a) t.1 = 0) ∧
      ∃ h : Vec k (r+1), eval (J h ∘ a) (pderiv t.2 t.1) ≠ 0 := by
    let S := (fun z : Vec k n ↦ z ∘ a) '' (V : Set _)
    obtain ⟨t,ht,van,_,⟨_,⟨u,rfl⟩,rfl⟩,found⟩ := tests a S ⟨_,⟨_,V.zero_mem,rfl⟩⟩
      (by rintro _ ⟨z,hz,rfl⟩; exact relation a z (sweep W hW (inc z hz)))
    exact ⟨t,ht,fun z hz ↦ van _ ⟨z,hz,rfl⟩,u,found⟩
  choose u hu vanish witness using pick
  let sel : A := fun a ↦ ⟨u a,hu a⟩
  apply Set.mem_iUnion.mpr
  refine ⟨order.symm sel,?_⟩
  change ¬ dimAtMost {y : Vec k n | Fin.append W y ∈ (tangentIncidence U e H _).carrier} r
  simp only [Equiv.apply_symm_apply,sel]
  intro small
  obtain ⟨P,nP,zero⟩ := coordinate_equation_of_dimension _ small (Nat.lt_succ_self r) (e ∘ Sum.inl)
  let R (a : ProjectionIndex d n) := linearPullback J (rename a (pderiv (u a).2 (u a).1))
  have ev (a) (v) : eval v (R a) = eval (J v ∘ a) (pderiv (u a).2 (u a).1) := by
    dsimp only [R]; rw [eval_linearPullback,eval_rename]
  have nR (a) : R a ≠ 0 := by
    obtain ⟨v,hit⟩ := witness a
    exact fun eq ↦ hit ((ev a v).symm.trans (eq ▸ map_zero _))
  apply mul_ne_zero (mul_ne_zero nP hn) (Finset.prod_ne_zero_iff.mpr (fun a _ ↦ nR a))
  apply MvPolynomial.funext
  intro v
  rw [map_mul,map_mul,map_prod,map_zero]
  by_cases mark : eval v H = 0
  · simp [mark]
  by_cases good : ∀ a, eval v (R a) ≠ 0
  · have piv : J v ∘ (e ∘ Sum.inl) = v := funext fun i ↦ by simp [J,chartSectionMap,chartVector,Function.comp_def]
    have mem := (tangentIncidence_mem U e H u W (J v)).mpr
      ⟨⟨hW,chartVector_mem e W v⟩,fun a i ↦ coordinateTangent_vanishes V a (u a).1 (vanish a)
        (LinearMap.mem_range_self J _) (LinearMap.mem_range_self J _),by rwa [piv],fun a ↦ (ev a v) ▸ good a⟩
    rw [show eval v P = 0 from piv ▸ zero (J v) mem,zero_mul,zero_mul]
  · push Not at good
    obtain ⟨a,ha⟩ := good
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) ha)

/-- The rank-four specialization used for three-spaces. -/
theorem markedSpaceChart_dimension [IsAlgClosed k] [CharZero k] {s n d h t : ℕ}
    (U : Chart k (4*s)) (e : Fin 4 ⊕ Fin s ≃ Fin n) (Z : Set (Vec k n)) (dim : dimAtMost Z d)
    (sweep : ∀ W ∈ U.carrier, chartSection e W ⊆ Z) (H : Poly k 4) (hn : H ≠ 0)
    (budget : d+h ≤ t+4)
    (fibres : ∀ (y : Vec k n), eval (y ∘ (e ∘ Sum.inl)) H ≠ 0 →
      ∀ (L : Submodule k (Vec k n)), finrank k L ≤ d → ∀ V : Chart k (4*s),
      (∀ W ∈ V.carrier, W ∈ U.carrier ∧ y ∈ chartSection e W ∧ LinearMap.range (chartSectionMap e W) ≤ L) →
      dimAtMost V.carrier h) : dimAtMost U.carrier t :=
  markedSubspaceChart_dimension (r := 3) U e Z dim sweep H hn budget fibres

/-- In an affine sweep of dimension at most 4+c, four-spaces containing
a fixed subspace of rank at least 4-j have at most j*c parameters.
Each additional independent marked vector costs at most c parameters. -/
theorem anchoredSpaceChart_dimension [IsAlgClosed k] [CharZero k] {s n c : ℕ}
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (Z : Set (Vec k n)) (dim : dimAtMost Z ((4+c:ℕ):ℤ))
    (j : ℕ) (A : Submodule k (Vec k n)) (rank : 4 ≤ finrank k A + j) (U : Chart k (4*s))
    (spaces : ∀ W ∈ U.carrier, A ≤ LinearMap.range (chartSectionMap e W) ∧ chartSection e W ⊆ Z) :
    dimAtMost U.carrier ((j*c:ℕ):ℤ) := by
  have full {A : Submodule k (Vec k n)} {U : Chart k (4*s)} (large : 4 ≤ finrank k A)
      (inside : ∀ W ∈ U.carrier, A ≤ LinearMap.range (chartSectionMap e W)) :
      dimAtMost U.carrier 0 := by
    apply dimAtMost_zero_of_finite
    apply Set.Subsingleton.finite
    intro W hW V hV
    have fixed (W) (hW : W ∈ U.carrier) : A = LinearMap.range (chartSectionMap e W) :=
      Submodule.eq_of_le_of_finrank_le (inside W hW) (by
        rw [LinearMap.finrank_range_of_inj (chartSectionMap_injective e W),finrank_fin_fun]
        exact large)
    apply chartSection_injective e
    rw [← chartSectionMap_range,← chartSectionMap_range,← fixed W hW,← fixed V hV]
  induction j generalizing A U with
  | zero =>
    simpa using full (by simpa using rank) (fun W hW ↦ (spaces W hW).1)
  | succ j ih =>
    by_cases large : 4 ≤ finrank k A
    · rcases full large (fun W hW ↦ (spaces W hW).1) with empty | ⟨a,eq,le⟩
      · exact Or.inl empty
      · exact Or.inr ⟨a,eq,le.trans (by positivity)⟩
    have dA : dimAtMost (A : Set (Vec k n)) (finrank k A) :=
      Or.inr ⟨finrank k A,subspace_affineDim A,le_rfl⟩
    obtain ⟨H,hn,van⟩ := coordinate_equation_of_dimension (A : Set (Vec k n)) dA
      (by omega : finrank k A < 4) (e ∘ Sum.inl)
    apply markedSpaceChart_dimension (h := j*c) U e Z dim (fun W hW ↦ (spaces W hW).2) H hn
      (by rw [Nat.succ_mul]; omega)
    intro y hy _ _ V members
    let A' := A ⊔ k ∙ y
    have next : finrank k A < finrank k A' := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne le_sup_left (fun eq ↦ hy (van y (eq.symm ▸
        ((show k ∙ y ≤ A' from le_sup_right) (Submodule.mem_span_singleton_self y))))))
    apply ih A' (by omega) V
    intro W hW
    obtain ⟨hU,through,_⟩ := members W hW
    exact ⟨sup_le (spaces W hU).1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ((chartSectionMap_range e W).ge through))),(spaces W hU).2⟩

end DimensionGrowth

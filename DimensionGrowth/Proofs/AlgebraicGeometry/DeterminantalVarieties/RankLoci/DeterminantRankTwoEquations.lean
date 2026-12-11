/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantIncidenceCoordinates
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Equations for the two rank-two frequency tests. They have
uniform degree at most four in affine-linear matrix entries. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

def determinantRankTwoTest {k : Type} [Field k] (scalar : Bool) (H A : Mat k 3) : Prop :=
  if scalar then ∃ c : k,H*A*H=c • H else (A*H).rank≤1 ∧ (A*H).trace=0

def determinantRankTwoTestIndex : Bool → Type
  | true => (Fin 3 × Fin 3) × (Fin 3 × Fin 3)
  | false => Option ((Fin 2 ↪ Fin 3) × (Fin 2 ↪ Fin 3))

instance (scalar : Bool) : Fintype (determinantRankTwoTestIndex scalar) := by
  cases scalar <;> unfold determinantRankTwoTestIndex <;> infer_instance

def determinantRankTwoEquation {R : Type} [CommRing R] (H A : Mat R 3) :
    (scalar : Bool) → determinantRankTwoTestIndex scalar → R
  | true,(p,q) => H p.1 p.2*(H*A*H) q.1 q.2-H q.1 q.2*(H*A*H) p.1 p.2
  | false,none => (A*H).trace
  | false,some (u,v) => ((A*H).submatrix u v).det

theorem determinantRankTwoTest_iff {k : Type} [Field k] (scalar : Bool) (H A : Mat k 3) :
    determinantRankTwoTest scalar H A ↔ ∀ i, determinantRankTwoEquation H A scalar i=0 := by
  cases scalar with
  | false =>
    change ((A*H).rank≤1 ∧ (A*H).trace=0) ↔ _
    constructor
    · rintro ⟨low,trace⟩ (_|⟨u,v⟩)
      · exact trace
      · by_contra nz
        have := (flagFrame_rank_iff_minor (A*H) 2).mpr ⟨u,v,nz⟩
        omega
    · intro van
      refine ⟨?_,van none⟩
      by_contra low
      obtain ⟨u,v,nz⟩ := (flagFrame_rank_iff_minor (A*H) 2).mp (by omega)
      exact nz (van (some (u,v)))
  | true =>
    change (∃ c : k,H*A*H=c • H) ↔ _
    constructor
    · rintro ⟨c,eq⟩ ⟨p,q⟩
      change H p.1 p.2*(H*A*H) q.1 q.2-H q.1 q.2*(H*A*H) p.1 p.2=0
      rw [eq]
      simp only [Matrix.smul_apply,smul_eq_mul]
      ring
    · intro van
      by_cases zero : H=0
      · exact ⟨0,by simp [zero]⟩
      obtain ⟨a,row⟩ := Function.ne_iff.mp zero
      obtain ⟨b,pivot⟩ := Function.ne_iff.mp row
      change H a b≠0 at pivot
      refine ⟨(H*A*H) a b/H a b,Matrix.ext fun i j ↦ ?_⟩
      change (H*A*H) i j=(H*A*H) a b/H a b*H i j
      field_simp
      have eq := van ((a,b),(i,j))
      change H a b*(H*A*H) i j-H i j*(H*A*H) a b=0 at eq
      linear_combination eq

theorem determinantRankTwoEquation_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (H A : Mat R 3) (scalar : Bool) (i : determinantRankTwoTestIndex scalar) :
    φ (determinantRankTwoEquation H A scalar i)=determinantRankTwoEquation (H.map φ) (A.map φ) scalar i := by
  have prod (X Y : Mat R 3) : (X*Y).map φ=X.map φ*Y.map φ :=
    Matrix.ext fun a b ↦ φ.map_matrix_mul X Y a b
  cases scalar with
  | true =>
    obtain ⟨p,q⟩ := i
    have eq := (prod (H*A) H).trans (congrArg (·*H.map φ) (prod H A))
    simp only [determinantRankTwoEquation,map_sub,map_mul]
    rw [←eq]
    rfl
  | false =>
    cases i with
    | none =>
      change φ (A*H).trace=(A.map φ*H.map φ).trace
      rw [←prod]
      simp [Matrix.trace,Matrix.diag,Matrix.map_apply]
    | some i =>
      obtain ⟨u,v⟩ := i
      change φ ((A*H).submatrix u v).det=_
      rw [determinantRankTwoEquation,←prod]
      exact φ.map_det ((A*H).submatrix u v)

theorem determinantRankTwoEquation_degree (n : ℕ) {k : Type} [Field k] (H A : Mat (Poly k n) 3)
    (h : ∀ a b,(H a b).totalDegree≤1) (a : ∀ i j,(A i j).totalDegree≤1)
    (s : Bool) (i : determinantRankTwoTestIndex s) : (determinantRankTwoEquation H A s i).totalDegree≤4 := by
  have two := determinantFrame_productDegree A H a h
  cases s with
  | true =>
    obtain ⟨p,q⟩ := i
    have three := determinantFrame_productDegree (H*A) H (determinantFrame_productDegree H A h a) h
    apply (totalDegree_sub ..).trans (max_le _ _)
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (h ..) (three ..))
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (h ..) (three ..))
  | false =>
    cases i with
    | none =>
      apply (totalDegree_finsetSum_le (fun t _ ↦ two t t)).trans (by decide)
    | some i =>
      obtain ⟨u,v⟩ := i
      exact (totalDegree_det_le (M:=(A*H).submatrix u v) (d:=2) (fun i j ↦ two _ _)).trans_eq (by decide)

theorem determinantRankTwoTest_complexity (n : ℕ) (s : Bool) : ∃ b, ∀ (k : Type) [Field k]
    (H A : Vec k n →ₗ[k] Mat k 3) (D : Mat k 3), complexity {z | determinantRankTwoTest s (H z) (A z+D)} b := by
  let m := Fintype.card (determinantRankTwoTestIndex s)+4
  refine ⟨n+m+1,?_⟩
  intro k _ H A D
  let P := determinantLinearMatrix H
  let Q := determinantLinearMatrix A+D.map (C : k →+* Poly k n)
  let F := determinantRankTwoEquation P Q s
  let ord := Fintype.equivFin (determinantRankTwoTestIndex s)
  let chart : Chart k n := ⟨List.ofFn (F ∘ ord.symm),[]⟩
  have deg (i j) : (Q i j).totalDegree≤1 := (totalDegree_add ..).trans (max_le (determinantLinearMatrix_degree A ..) (by simp [Matrix.map_apply]))
  have budget : chart.bounded m := by
    refine ⟨by simp [chart,m],?_⟩
    intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show g∈List.ofFn (F ∘ ord.symm) by simpa [chart] using hg)
    exact (determinantRankTwoEquation_degree n P Q (determinantLinearMatrix_degree H) deg s _).trans (Nat.le_add_left ..)
  have value (z : Vec k n) (i) : eval z (F i)=determinantRankTwoEquation (H z) (A z+D) s i := by
    have q : Q.map (eval z)=A z+D := by
      ext a b
      change eval z (determinantLinearMatrix A a b+C (D a b))=A z a b+D a b
      rw [map_add,eval_C]
      exact congrArg (·+D a b) (congrFun (congrFun (determinantLinearMatrix_eval A z) a) b)
    exact (determinantRankTwoEquation_map _ P Q s i).trans (by rw [determinantLinearMatrix_eval,q])
  have eq : {z | determinantRankTwoTest s (H z) (A z+D)}=chart.carrier := by
    ext z
    rw [show z∈chart.carrier ↔ ∀ i, eval z (F (ord.symm i))=0 by simp [chart,Chart.carrier]]
    change determinantRankTwoTest s (H z) (A z+D) ↔ _
    rw [determinantRankTwoTest_iff]
    exact ⟨fun all i ↦ (value z _).trans (all _),fun all i ↦ by simpa only [value,ord.symm_apply_apply] using all (ord i)⟩
  exact eq ▸ Chart.complexity_carrier budget

end DimensionGrowth

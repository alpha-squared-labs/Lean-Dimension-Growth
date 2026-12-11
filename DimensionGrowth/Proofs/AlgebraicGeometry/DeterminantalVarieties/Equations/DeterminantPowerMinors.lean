/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantIncidenceCoordinates
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The three columns consisting of the entries of the identity,
the matrix and its square test cyclicity. Their minors commute
with every specialization and have uniformly bounded degree. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

def determinantPowerMatrix {R : Type} [CommRing R] (J : Mat R 3) : Matrix (Fin 9) (Fin 3) R :=
  Matrix.of fun p i ↦ (![1,J,J^2] : Fin 3 → Mat R 3) i
    ((finProdFinEquiv (m:=3) (n:=3)).symm p).1 ((finProdFinEquiv (m:=3) (n:=3)).symm p).2

theorem determinantPowerMatrix_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (J : Mat R 3) :
    (determinantPowerMatrix J).map φ=determinantPowerMatrix (J.map φ) := by
  ext p i
  let g := (finProdFinEquiv (m:=3) (n:=3)).symm p
  fin_cases i
  · change φ ((1 : Mat R 3) g.1 g.2)=(1 : Mat S 3) g.1 g.2
    by_cases eq : g.1=g.2 <;> simp [Matrix.one_apply,eq]
  · rfl
  · change φ ((J^2) g.1 g.2)=((J.map φ)^2) g.1 g.2
    simpa only [pow_two] using φ.map_matrix_mul J J g.1 g.2

theorem determinantPowerMatrix_cyclic {k : Type} [Field k] (J : Mat k 3) :
    LinearIndependent k (![1,J,J^2] : Fin 3 → Mat k 3) ↔ 3≤(determinantPowerMatrix J).rank := by
  let M := determinantPowerMatrix J
  let K := ternaryMatrixFrame k
  have cols : LinearIndependent k M.col ↔ 3=M.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,M.finrank_span_range_col,Fintype.card_fin]
  have same : M.col=K.symm ∘ (![1,J,J^2] : Fin 3 → Mat k 3) := rfl
  change _ ↔ 3≤M.rank
  constructor
  · intro indep
    apply (cols.mp ?_).le
    rw [same]
    exact indep.map' K.symm.toLinearMap (LinearMap.ker_eq_bot.mpr K.symm.injective)
  · intro rank
    have independent := cols.mpr (Nat.le_antisymm rank M.rank_le_width)
    rw [same] at independent
    exact LinearIndependent.of_comp K.symm.toLinearMap independent

theorem determinantPowerMatrix_minorDegree {k : Type} [Field k] {n d : ℕ} (J : Mat (Poly k n) 3)
    (degree : ∀ a b, (J a b).totalDegree≤d) (u : Fin 3 ↪ Fin 9) (v : Fin 3 ↪ Fin 3) :
    ((determinantPowerMatrix J).submatrix u v).det.totalDegree≤6*d := by
  have entry (p : Fin 9) (i : Fin 3) : (determinantPowerMatrix J p i).totalDegree≤d+d := by
    let g := (finProdFinEquiv (m:=3) (n:=3)).symm p
    fin_cases i
    · change ((1 : Mat (Poly k n) 3) g.1 g.2).totalDegree≤d+d
      by_cases eq : g.1=g.2 <;> simp [Matrix.one_apply,eq]
    · exact (degree g.1 g.2).trans (Nat.le_add_right ..)
    · change ((J^2) g.1 g.2).totalDegree≤d+d
      rw [pow_two]
      exact determinantFrame_productDegree J J degree degree g.1 g.2
  have cap := totalDegree_det_le (M:=(determinantPowerMatrix J).submatrix u v) (d:=d+d) (fun a b ↦ entry _ _)
  rw [Fintype.card_fin] at cap
  exact cap.trans_eq (by omega)

theorem determinantNoncyclic_complexity (n d : ℕ) : ∃ b, ∀ (k : Type) [Field k] (J : Mat (Poly k n) 3),
    (∀ a b, (J a b).totalDegree≤d) →
    complexity {x : Vec k n | ¬LinearIndependent k (![1,J.map (eval x),(J.map (eval x))^2] : Fin 3 → Mat k 3)} b := by
  let I := (Fin 3 ↪ Fin 9) × (Fin 3 ↪ Fin 3)
  let b := Fintype.card I+6*d
  refine ⟨n+b+1,?_⟩
  intro k _ J deg
  let F (i : I) := ((determinantPowerMatrix J).submatrix i.1 i.2).det
  let ord := Fintype.equivFin I
  let chart : Chart k n := ⟨List.ofFn (F ∘ ord.symm),[]⟩
  have budget : chart.bounded b := by
    refine ⟨by simp [chart,b],?_⟩
    intro g hg
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show g∈List.ofFn (F ∘ ord.symm) by simpa [chart] using hg)
    exact (determinantPowerMatrix_minorDegree J deg _ _).trans (Nat.le_add_left ..)
  have val (x : Vec k n) (i : I) : eval x (F i)=((determinantPowerMatrix (J.map (eval x))).submatrix i.1 i.2).det := by
    rw [←determinantPowerMatrix_map]
    exact (eval x).map_det _
  have eq : {x : Vec k n | ¬LinearIndependent k (![1,J.map (eval x),(J.map (eval x))^2] : Fin 3 → Mat k 3)}=chart.carrier := by
    ext x
    rw [show x∈chart.carrier ↔ ∀ i, eval x (F (ord.symm i))=0 by simp [chart,Chart.carrier]]
    change ¬LinearIndependent k _ ↔ _
    rw [determinantPowerMatrix_cyclic,flagFrame_rank_iff_minor]
    constructor
    · intro no i
      by_contra nz
      exact no ⟨_,_,(val x (ord.symm i)) ▸ nz⟩
    · rintro all ⟨u,v,nz⟩
      have z := all (ord (u,v))
      rw [ord.symm_apply_apply,val] at z
      exact nz z
  exact eq ▸ Chart.complexity_carrier budget

theorem determinantNoncyclic_map {E L : Type} [Field E] [Field L] (φ : E →+* L) (J : Mat E 3)
    (dependent : ¬LinearIndependent E (![1,J,J^2] : Fin 3 → Mat E 3)) :
    ¬LinearIndependent L (![1,J.map φ,(J.map φ)^2] : Fin 3 → Mat L 3) := by
  intro cyclic
  obtain ⟨u,v,witness⟩ := (flagFrame_rank_iff_minor _ 3).mp ((determinantPowerMatrix_cyclic _).mp cyclic)
  apply dependent
  apply (determinantPowerMatrix_cyclic J).mpr
  refine (flagFrame_rank_iff_minor _ 3).mpr ⟨u,v,?_⟩
  intro zero
  apply witness
  rw [←determinantPowerMatrix_map]
  exact (φ.map_det _).symm.trans ((congrArg φ zero).trans φ.map_zero)

theorem determinantPowerMatrix_cyclic_smul {k : Type} [Field k] (J : Mat k 3) (s : k) (nz : s≠0) :
    LinearIndependent k (![1,s • J,(s • J)^2] : Fin 3 → Mat k 3) ↔
      LinearIndependent k (![1,J,J^2] : Fin 3 → Mat k 3) := by
  let u := Units.mk0 s nz
  let w : Fin 3 → kˣ := ![1,u,u^2]
  have eq : (![1,s • J,(s • J)^2] : Fin 3 → Mat k 3)=w • (![1,J,J^2] : Fin 3 → Mat k 3) := by
    funext i
    fin_cases i <;> simp [w,u,smul_pow,Units.smul_def]
  rw [eq,LinearIndependent.units_smul_iff]

end DimensionGrowth

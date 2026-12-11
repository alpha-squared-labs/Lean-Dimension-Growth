/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.ResidualPencilMembers

/-! A fixed finite linear system of binary cubics represents the Chow
evaluations of each smooth residual conic. Its height comparison is
uniform in the original surface, the line and the pencil coordinates. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth
namespace CubicLinePencil

variable {k : Type} [Field k] {F : Poly k 4} {L : Submodule k (Vec k 4)} (P : CubicLinePencil F L)

def gridForm (i : ConicTestGrid) : Poly k 2 :=
  P.incidenceForm (quadraticGridPoint i.1) (quadraticGridPoint i.2)

theorem gridForm_homogeneous (i : ConicTestGrid) : (P.gridForm i).IsHomogeneous 3 :=
  (P.incidenceForm_spec _ _).1

/-- One quadratic polynomial on the space of Plücker tuples for a pencil member. -/
def contractionForm (t : Vec k 2) : Poly k 6 :=
  linearPullback (pluckerContraction (P.planeNormal t)).mulVecLin (P.residualQuadric t)

theorem contractionForm_homogeneous (t : Vec k 2) : (P.contractionForm t).IsHomogeneous 2 :=
  homogeneous_linearPullback _ (P.residualQuadric_homogeneous t)

theorem contractionForm_value (t : Vec k 2) (v w : Vec k 4) :
    eval (pluckerSix v w) (P.contractionForm t) =
      eval (dot (P.planeNormal t) v • w - dot (P.planeNormal t) w • v) (P.residualQuadric t) := by
  rw [contractionForm,eval_linearPullback,Matrix.mulVecLin_apply,pluckerContraction_value]

theorem gridForm_value (t : Vec k 2) (i : ConicTestGrid) :
    eval t (P.gridForm i) = eval (chowGridPoint i) (P.contractionForm t) :=
  ((P.incidenceForm_spec _ _).2 t).trans (P.contractionForm_value t _ _).symm

theorem gridForm_map {E : Type} [Field E] (ι : k →+* E) (i : ConicTestGrid) :
    MvPolynomial.map ι (P.gridForm i) = (P.baseChange ι).gridForm i := by
  have point (u : Fin 4 → Fin 3) : ι ∘ (quadraticGridPoint u : Vec k 4) = quadraticGridPoint u := by
    funext j; exact map_natCast ι _
  exact (P.incidenceForm_map ι _ _).trans (by rw [point,point]; rfl)

/-- The finite grid detects even the singular members after extension to
the algebraic closure. There is no common geometric projective zero. -/
theorem gridForm_noBasepoint [CharZero k] (geo : geoForm 3 F) (t : Vec (Alg k) 2) (nt : t ≠ 0) :
    ∃ i : ConicTestGrid, eval t (geometric (P.gridForm i)) ≠ 0 := by
  let ι := algebraMap k (Alg k)
  let E := P.baseChange ι
  obtain ⟨v,w,nonzero⟩ := E.incidence_noBasepoint (geo.1.map _) geo.2 t nt
  obtain ⟨i,hi⟩ := chowGrid_detects _ (E.contractionForm_homogeneous t) v w
    (fun z ↦ nonzero ((E.contractionForm_value t v w).symm.trans z))
  refine ⟨i,?_⟩
  rw [geometric,P.gridForm_map,show eval t (E.gridForm i) = _ from E.gridForm_value t i]
  exact hi

theorem residualConic_geometricChow [CharZero k] (S : Set (Vec (Alg k) 4))
    (data : residualConicOnLine F L S) (Ψ : Poly k 6) (chow : chowConic S Ψ) :
    ∃ t : Vec k 2, t ≠ 0 ∧ S = P.member t ∧ ∃ c : Alg k, c ≠ 0 ∧
      ∀ v w : Vec (Alg k) 4, eval (pluckerSix v w) (geometric Ψ) =
        c * eval (pluckerSix v w) ((P.baseChange (algebraMap k (Alg k))).contractionForm (algebraMap k (Alg k) ∘ t)) := by
  let ι := algebraMap k (Alg k)
  let E := P.baseChange ι
  obtain ⟨t,nt,member,J,frame,irr⟩ := P.residualConic_framedMember S data
  let y := P.planeNormal t
  have normal : E.planeNormal (ι ∘ t) = ι ∘ y := by funext i; simp [E,planeNormal,y,baseChange]
  have quad : E.residualQuadric (ι ∘ t) = geometric (P.residualQuadric t) := by simp [E,residualQuadric,geometric,baseChange,ι]
  have ny := P.normal_ne_zero nt
  have ny' : ι ∘ y ≠ 0 := fun h ↦ ny (funext fun i ↦ ι.injective ((congrFun h i).trans ι.map_zero.symm))
  have ir := irr.2
  change Irreducible (MvPolynomial.map ι (linearPullback J.mulVecLin (P.residualQuadric t))) at ir
  rw [linearPullback_baseChange,Matrix.toMatrix'_mulVecLin] at ir
  have zeros := chowConic_contraction_zero_iff y (P.residualQuadric t) (P.residualQuadric_homogeneous t) Ψ
    (show chowConic (P.member t) Ψ from member ▸ chow)
  obtain ⟨c,nc,values⟩ := planeQuadric_tests_proportional (ι ∘ y) ny' (geometric (P.residualQuadric t))
    ((P.residualQuadric_homogeneous t).map ι) (geometric Ψ) (chow.1.map ι) _ frame ir zeros
  refine ⟨t,nt,member,c,nc,fun v w ↦ ?_⟩
  rw [show (P.baseChange ι).contractionForm _ = E.contractionForm (ι ∘ t) from rfl,
    E.contractionForm_value,normal,quad]
  exact values v w

/-- The common scalar for the finite evaluation tuples is rational. It
can be recovered from any one nonzero grid coordinate. -/
theorem residualConic_gridCoordinates [CharZero k] (geo : geoForm 3 F) (S : Set (Vec (Alg k) 4))
    (data : residualConicOnLine F L S) (Ψ : Poly k 6) (chow : chowConic S Ψ) :
    ∃ t : Vec k 2, t ≠ 0 ∧ S = P.member t ∧ ∃ c : k, c ≠ 0 ∧
      ∀ i : ConicTestGrid, eval (chowGridPoint i) Ψ = c * eval t (P.gridForm i) := by
  let ι := algebraMap k (Alg k)
  obtain ⟨t,nt,member,b,nb,values⟩ := P.residualConic_geometricChow S data Ψ chow
  let x (i : ConicTestGrid) := eval (chowGridPoint i) Ψ
  let z (i : ConicTestGrid) := eval t (P.gridForm i)
  have test (i : ConicTestGrid) : ι ∘ (chowGridPoint i : Vec k 6) = chowGridPoint i := by
    funext j
    fin_cases j <;> simp [chowGridPoint,pluckerSix,quadraticGridPoint]
  have eq (i : ConicTestGrid) : ι (x i) = b * ι (z i) := by
    simp only [x,z,map_eval,test,P.gridForm_map,(P.baseChange ι).gridForm_value]
    exact values _ _
  have ng : ι ∘ t ≠ 0 := fun h ↦ nt (funext fun j ↦ ι.injective ((congrFun h j).trans ι.map_zero.symm))
  obtain ⟨i,nonzero⟩ := P.gridForm_noBasepoint geo (ι ∘ t) ng
  have nz : ι (z i) ≠ 0 := by simpa only [z,map_eval,ι,geometric] using nonzero
  let c := x i / z i
  have bc : ι c = b := by
    change ι (x i / z i) = b
    rw [map_div₀,eq,mul_div_cancel_right₀ _ nz]
  refine ⟨t,nt,member,c,fun h ↦ nb (bc ▸ h ▸ ι.map_zero),fun j ↦ ι.injective ?_⟩
  change ι (x j) = ι (c * z j)
  rw [eq,map_mul,bc]

/-- One number-field constant bounds the height of a projective image
point by the coefficient height of its given Chow equation. -/
theorem residualConic_gridHeight (K : Type) [Field K] [NumberField K] : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (F : Poly K 4) (L : Submodule K (Vec K 4)) (P : CubicLinePencil F L), geoForm 3 F →
      ∀ (S : Set (Vec (Alg K) 4)) (Ψ : Poly K 6), residualConicOnLine F L S → chowConic S Ψ →
        ∃ t : Vec K 2, t ≠ 0 ∧ S = P.member t ∧
          Height.mulHeight (fun i ↦ eval t (P.gridForm i)) ≤ C * coeffHeight Ψ := by
  obtain ⟨C,h,est⟩ := chowGrid_height K
  refine ⟨C,h,fun F L P geo S Ψ data chow ↦ ?_⟩
  obtain ⟨t,nt,member,c,nc,values⟩ := P.residualConic_gridCoordinates geo S data Ψ chow
  refine ⟨t,nt,member,?_⟩
  have tuple : (fun i ↦ eval (chowGridPoint i) Ψ) = c • fun i ↦ eval t (P.gridForm i) := funext values
  have ht := est Ψ chow.1
  rwa [tuple,Height.mulHeight_smul_eq_mulHeight _ nc] at ht

end CubicLinePencil
end DimensionGrowth

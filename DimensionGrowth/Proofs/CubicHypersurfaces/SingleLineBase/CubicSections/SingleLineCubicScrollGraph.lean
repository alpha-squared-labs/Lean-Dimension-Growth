/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollProjection
import Mathlib.Algebra.Module.Submodule.Union
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuadraticSyzygy
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil
import Mathlib.Algebra.MvPolynomial.Funext

/-! A line in the cubic image with full projection onto the first two
outputs is the graph of a binary linear map. The projected scroll has at
most one such line. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k]

def squareMonomials (k : Type) [Field k] : Fin 3 → Poly k 2 := ![X 0^2,X 0*X 1,X 1^2]

def squareForm (L : Dual k (Vec k 3)) : Poly k 2 :=
  ∑ j,C (L (Pi.single j 1))*squareMonomials k j

theorem squareForm_hom (L : Dual k (Vec k 3)) : (squareForm L).IsHomogeneous 2 := by
  apply (homogeneousSubmodule (Fin 2) k 2).sum_mem
  intro i _;apply MvPolynomial.IsHomogeneous.C_mul
  fin_cases i <;> first | exact isHomogeneous_X_pow _ _ | exact (isHomogeneous_X ..).mul (isHomogeneous_X ..)

theorem squareForm_eval (L : Dual k (Vec k 3)) (x : Vec k 2) :
    eval x (squareForm L)=L (binaryMomentValue x) := by
  have ev (i : Fin 3) : eval x (squareMonomials k i)=binaryMomentValue x i := by
    fin_cases i <;> simp [squareMonomials,binaryMomentValue]
  have ex : ∑ i,(binaryMomentValue x i) • Pi.single i (1:k)=binaryMomentValue x := by
    funext j;simp [Pi.single_apply,mul_ite]
  calc
    _ = ∑ i,(binaryMomentValue x i)*L (Pi.single i 1) := by simp [squareForm,ev,mul_comm]
    _ = L (binaryMomentValue x) := by
      conv_rhs => rw [←ex,map_sum]
      simp

theorem squareForm_eq_zero_iff (L : Dual k (Vec k 3)) : squareForm L=0 ↔ L=0 := by
  constructor
  · intro zero
    have val (x) : L (binaryMomentValue x)=0 := (squareForm_eval L x).symm.trans (zero ▸ map_zero _)
    have first : binaryMomentValue (![1,0] : Vec k 2)=Pi.single 0 1 := by
      funext i;fin_cases i <;> simp [binaryMomentValue]
    have last : binaryMomentValue (![0,1] : Vec k 2)=Pi.single 2 1 := by
      funext i;fin_cases i <;> simp [binaryMomentValue]
    have three : Pi.single 0 (1:k)+Pi.single 1 1+Pi.single 2 1=binaryMomentValue (![1,1] : Vec k 2) := by
      funext i;fin_cases i <;> simp [binaryMomentValue]
    have a : L (Pi.single 0 1)=0 := first ▸ val ![1,0]
    have c : L (Pi.single 2 1)=0 := last ▸ val ![0,1]
    have b : L (Pi.single 0 1+Pi.single 1 1+Pi.single 2 1)=0 := three ▸ val ![1,1]
    rw [map_add,map_add,a,c,zero_add,add_zero] at b
    apply (Pi.basisFun k (Fin 3)).ext;intro i;rw [Pi.basisFun_apply];fin_cases i <;> assumption
  · rintro rfl
    simp [squareForm]

theorem moment_smul (a : k) (x : Vec k 2) : binaryMomentValue (a • x)=a^2 • binaryMomentValue x := by
  funext i;fin_cases i <;> simp [binaryMomentValue] <;> ring

namespace Frame
variable {M : NormalForms k 4 4} (D : Frame M)

/-- The homogeneous cubic testing whether a fixed graph meets the
ruling of binary direction x away from the directrix. -/
def graphCubic (T : Vec k 2 →ₗ[k] Vec k 2) : Poly k 2 :=
  let U := D.h-T.comp D.q
  X 0*squareForm ((LinearMap.proj 1).comp U)-X 1*squareForm ((LinearMap.proj 0).comp U)

theorem graphCubic_hom (T : Vec k 2 →ₗ[k] Vec k 2) : (D.graphCubic T).IsHomogeneous 3 :=
  ((isHomogeneous_X ..).mul (squareForm_hom _)).sub ((isHomogeneous_X ..).mul (squareForm_hom _))

theorem graphCubic_eval (T : Vec k 2 →ₗ[k] Vec k 2) (x : Vec k 2) :
    eval x (D.graphCubic T)=x 0*(D.h (binaryMomentValue x) 1-T (D.q (binaryMomentValue x)) 1)-
      x 1*(D.h (binaryMomentValue x) 0-T (D.q (binaryMomentValue x)) 0) := by
  simp [graphCubic,squareForm_eval]

theorem graphCubic_zero_of_line [IsAlgClosed k] (T : Vec k 2 →ₗ[k] Vec k 2)
    (line : ∀ y,D.output.symm (y,T y)∈zeroLocus k (vanishingIdeal k (Set.range M.mapValue))) :
    D.graphCubic T=0 := by
  classical
  by_contra nz
  obtain ⟨S,_,roots⟩ := SixRegular.binary_rootLines (by decide) (D.graphCubic_hom T) nz
  let planes : Option S → Submodule k (Vec k 2)
    | none => ⊥
    | some s => k ∙ D.q (binaryMomentValue s.val.rep)
  have proper (s) : planes s≠⊤ := by
    cases s with
    | none => exact bot_ne_top
    | some s =>
      intro eq
      have cap : finrank k (k ∙ D.q (binaryMomentValue s.val.rep))≤1 := by
        by_cases z : D.q (binaryMomentValue s.val.rep)=0
        · rw [z,Submodule.span_zero_singleton,finrank_bot];decide
        · rw [finrank_span_singleton z]
      change finrank k (planes (some s))≤1 at cap
      rw [eq,finrank_top,finrank_fin_fun] at cap
      omega
  obtain ⟨y,avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top planes proper
  have ny : y≠0 := fun h ↦ avoid none (h ▸ Submodule.zero_mem _)
  obtain ⟨x,a,b,_,rep⟩ := D.closure_ruling _ (line y)
  have hv := congrArg D.output rep
  rw [D.output.apply_symm_apply,D.rulingMap_val] at hv
  have ay : y=a • D.q (binaryMomentValue x) := congrArg Prod.fst hv
  have nb : a≠0 := fun z ↦ ny (by rw [ay,z,zero_smul])
  have by' : a • T (D.q (binaryMomentValue x))=a • D.h (binaryMomentValue x)+b • x := by
    rw [←map_smul,←ay];exact congrArg Prod.snd hv
  have e₀ : a*T (D.q (binaryMomentValue x)) 0=a*D.h (binaryMomentValue x) 0+b*x 0 := congrFun by' 0
  have e₁ : a*T (D.q (binaryMomentValue x)) 1=a*D.h (binaryMomentValue x) 1+b*x 1 := congrFun by' 1
  have root : eval x (D.graphCubic T)=0 := by
    rw [D.graphCubic_eval]
    apply (mul_eq_zero.mp (show a*_=0 by linear_combination x 1*e₀-x 0*e₁)).resolve_left nb
  obtain ⟨γ,mem,inγ⟩ := (roots x).mp root
  obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp (γ.submodule_eq ▸ inγ)
  apply avoid (some ⟨γ,mem⟩)
  refine Submodule.mem_span_singleton.mpr ⟨a*s^2,?_⟩
  rw [ay,←eq,moment_smul,map_smul,smul_smul]

/-- A graph satisfying the cubic identity cannot meet a common nonzero
root of the two horizontal quadrics, by the exterior-centre test. -/
theorem graphCubic_noBase (T : Vec k 2 →ₗ[k] Vec k 2) (test : D.graphCubic T=0)
    (x : Vec k 2) (zero : D.q (binaryMomentValue x)=0) : x=0 := by
  by_contra nx
  have van := congrArg (eval x) test
  rw [D.graphCubic_eval,zero,map_zero,map_zero] at van
  obtain ⟨a,eq⟩ := binary_multiple nx (by simpa using van)
  exact D.outside x nx zero (Submodule.mem_span_singleton.mpr ⟨a,eq.symm⟩)

theorem graphCubic_unique [IsAlgClosed k] {T U : Vec k 2 →ₗ[k] Vec k 2}
    (t : D.graphCubic T=0) (u : D.graphCubic U=0) : T=U := by
  let V := T-U
  let F (i : Fin 2) := squareForm ((LinearMap.proj i).comp D.q)
  let a (j : Fin 2) := V (Pi.single j 1) 1
  let b (j : Fin 2) := V (Pi.single j 1) 0
  let P (j : Fin 2) : Poly k 2 := C (a j)*X 0-C (b j)*X 1
  have linear (j) : (P j).IsHomogeneous 1 := ((isHomogeneous_X ..).C_mul _).sub ((isHomogeneous_X ..).C_mul _)
  have coeff (j : Fin 2) (x : Vec k 2) : eval x (F j)=D.q (binaryMomentValue x) j := squareForm_eval _ _
  have dep : P 0*F 0+P 1*F 1=0 := by
    apply MvPolynomial.funext
    intro x
    let y := D.q (binaryMomentValue x)
    have ext (j) : y 0*V (Pi.single 0 1) j+y 1*V (Pi.single 1 1) j=V y j := by
      have split : y=y 0 • Pi.single 0 1+y 1 • Pi.single 1 1 := by funext i;fin_cases i <;> simp
      conv_rhs => rw [split,map_add,map_smul,map_smul]
      rfl
    have e := congrArg (eval x) t
    have f := congrArg (eval x) u
    rw [D.graphCubic_eval,map_zero] at e f
    simp only [map_add,map_mul,P,map_sub,eval_C,eval_X,coeff,map_zero]
    change (a 0*x 0-b 0*x 1)*y 0+(a 1*x 0-b 1*x 1)*y 1=0
    have r (j) : y 0*V (Pi.single 0 1) j+y 1*V (Pi.single 1 1) j=T y j-U y j := ext j
    dsimp only [a,b]
    change x 0*(_-T y 1)-x 1*(_-T y 0)=0 at e
    change x 0*(_-U y 1)-x 1*(_-U y 0)=0 at f
    linear_combination x 0*r 1-x 1*r 0+f-e
  have nop (x : Vec k 2) (f : eval x (F 0)=0) (g : eval x (F 1)=0) : x=0 := by
    apply D.graphCubic_noBase T t x
    funext i;fin_cases i <;> first | exact (coeff _ _).symm.trans f | exact (coeff _ _).symm.trans g
  obtain ⟨z₀,z₁⟩ := binaryQuadrics_linearSyzygy (squareForm_hom _) (squareForm_hom _) nop (linear 1).totalDegree_le dep
  have zz (j : Fin 2) : P j=0 := by fin_cases j <;> assumption
  have zero : V=0 := by
    apply (Pi.basisFun k (Fin 2)).ext
    intro j
    rw [Pi.basisFun_apply]
    have s := congrArg (eval (![1,0] : Vec k 2)) (zz j)
    have l := congrArg (eval (![0,1] : Vec k 2)) (zz j)
    simp [P] at s l
    funext i;fin_cases i <;> first | exact l | exact s
  exact sub_eq_zero.mp zero

/-- The cubic image admits at most one projective line whose vector
two-space projects isomorphically to the horizontal output plane. -/
theorem graphLine_unique [IsAlgClosed k] {T U : Vec k 2 →ₗ[k] Vec k 2}
    (first : ∀ y,D.output.symm (y,T y)∈zeroLocus k (vanishingIdeal k (Set.range M.mapValue)))
    (second : ∀ y,D.output.symm (y,U y)∈zeroLocus k (vanishingIdeal k (Set.range M.mapValue))) : T=U :=
  D.graphCubic_unique (D.graphCubic_zero_of_line T first) (D.graphCubic_zero_of_line U second)

end Frame
end DimensionGrowth.SingleLineCubicScroll

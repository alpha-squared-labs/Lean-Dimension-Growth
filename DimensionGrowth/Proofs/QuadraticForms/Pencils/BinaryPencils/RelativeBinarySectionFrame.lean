/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.PluckerCoordinates
public import DimensionGrowth.Statements.Reductions
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! An adapted original-coordinate basis for a two-dimensional quotient
on which the cubic is squarefree. Its last two rows are a section of the
given quotient map. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem relativeBinary_sectionFrame {k : Type} [Field k] [NumberField k] {n : ℕ}
    {F : Poly k n} {U W : Submodule k (Vec k n)} (sub : U≤W) (binary : binarySquarefreeOn F U W) :
    ∃ (A : Matrix (Fin (finrank k U)) (Fin n) k) (D L : Matrix (Fin 2) (Fin n) k) (G : Poly k 2),
      G.IsHomogeneous 3 ∧ Squarefree (geometric G) ∧ G≠0 ∧
      rowMinor A≠0 ∧ rowMinor (fromRows A D)≠0 ∧
      planeHeight U=Height.mulHeight (rowMinor A) ∧ planeHeight W=Height.mulHeight (rowMinor (fromRows A D)) ∧
      A*Lᵀ=0 ∧ D*Lᵀ=1 ∧ ∀ C : Matrix (Fin 2) (Fin (finrank k U)) k, linearPullback (D-C*A)ᵀ.mulVecLin F=G := by
  classical
  obtain ⟨y,G,onto,sf,gh,ng,ker,val⟩ := binary
  obtain ⟨R,inverse⟩ := y.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (z) : y (R z)=z := DFunLike.congr_fun inverse z
  let inc := Submodule.inclusion sub
  have van (u : U) : y (inc u)=0 := (ker (inc u)).mpr u.property
  let J := inc.coprod R
  have sur : Function.Surjective J := by
    intro x
    have member : (x-R (y x) : W).val∈U := (ker _).mp (by rw [map_sub,right,sub_self])
    let u : U := ⟨_,member⟩
    refine ⟨(u,y x),?_⟩
    change (x-R (y x))+R (y x)=x
    abel
  have inj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,z⟩ h
    change inc u+R z=0 at h
    have hz : z=0 := by simpa only [map_add,van,right,map_zero,zero_add] using congrArg y h
    subst z
    have hu : inc u=0 := by simpa using h
    exact Prod.ext (Subtype.ext (congrArg (fun w : W ↦ w.val) hu)) rfl
  let e := finBasis k U
  let b := (e.prod (Pi.basisFun k (Fin 2))).map (LinearEquiv.ofBijective J ⟨inj,sur⟩)
  let A := Matrix.of fun i ↦ (e i : Vec k n)
  let D := Matrix.of fun j ↦ (R (Pi.single j 1):Vec k n)
  let P := fromRows A D
  have bp : (Matrix.of fun i ↦ (b i : Vec k n))=P := by
    ext i s
    rcases i with i | j <;> simp [b,Basis.map_apply,J,A,D,P,inc]
    · change (inc (e i) + R 0 : W).val s=(e i).val s
      rw [map_zero,add_zero]; rfl
    · change (inc 0 + R (Pi.single j 1) : W).val s=(R (Pi.single j 1)).val s
      rw [map_zero,zero_add]
  have nx {m : Type} [Fintype m] [DecidableEq m] {Z : Submodule k (Vec k n)} (f : Basis m k Z) :
      rowMinor (Matrix.of fun i ↦ (f i : Vec k n))≠0 := by
    obtain ⟨i,ni⟩ := some_minor_ne_zero (Matrix.of fun i ↦ (f i : Vec k n)) (f.linearIndependent.map' _ Z.ker_subtype)
    exact fun eq ↦ ni (congrFun eq i)
  obtain ⟨Y,extension⟩ := y.exists_extend
  let L := Y.toMatrix'
  have read (w : W) : L*ᵥ w.val=y w := (Y.toMatrix'_mulVec _).trans (DFunLike.congr_fun extension w)
  have zero : A*Lᵀ=0 := by
    ext i j
    change A.row i ⬝ᵥ L.row j=0
    exact (dotProduct_comm ..).trans (congrFun ((read (inc (e i))).trans (van _)) j)
  have dual : D*Lᵀ=1 := by
    ext i j
    change D.row i ⬝ᵥ L.row j=(1:Mat k 2) i j
    have eq := congrFun ((read (R (Pi.single i 1))).trans (right _)) j
    rw [dotProduct_comm]
    change (L*ᵥ (R (Pi.single i 1)).val) j=(1:Mat k 2) i j
    simpa only [Matrix.one_apply,Pi.single_apply,eq_comm (a:=j) (b:=i)] using eq
  have np : rowMinor P≠0 := by rw [←bp]; exact nx b
  refine ⟨A,D,L,G,gh,sf,ng,nx e,np,planeHeight_eq_basisMinors _ e,
    (planeHeight_eq_basisMinors _ b).trans (congrArg (fun M ↦ Height.mulHeight (rowMinor M)) bp),zero,dual,?_⟩
  intro C
  let X := D-C*A
  have upper : X*Lᵀ=1 := by simp [X,Matrix.sub_mul,Matrix.mul_assoc,zero,dual]
  have img (t : Vec k 2) : Xᵀ*ᵥt∈W := by
    rw [show Xᵀ=Dᵀ-Aᵀ*Cᵀ by simp only [X,transpose_sub,transpose_mul],Matrix.sub_mulVec,←Matrix.mulVec_mulVec]
    apply W.sub_mem
    · rw [Matrix.mulVec_eq_sum]
      apply W.sum_mem
      intro i _
      simpa [D,Pi.smul_def,mul_comm] using W.smul_mem (t i) (R (Pi.single i 1)).property
    · rw [Matrix.mulVec_eq_sum]
      apply W.sum_mem
      intro i _
      simpa [A,Pi.smul_def,mul_comm] using W.smul_mem ((Cᵀ*ᵥt) i) (sub (e i).property)
  apply MvPolynomial.funext
  intro t
  rw [eval_linearPullback]
  change eval (Xᵀ*ᵥ t) F=eval t G
  have eq : y ⟨Xᵀ*ᵥ t,img t⟩=t := by
    have dualX : L*Xᵀ=1 := by simpa only [transpose_mul,transpose_transpose,transpose_one] using congrArg Matrix.transpose upper
    rw [←read,Matrix.mulVec_mulVec,dualX,one_mulVec]
  exact (val ⟨_,img t⟩).trans (congrArg (fun z ↦ eval z G) eq)

end DimensionGrowth

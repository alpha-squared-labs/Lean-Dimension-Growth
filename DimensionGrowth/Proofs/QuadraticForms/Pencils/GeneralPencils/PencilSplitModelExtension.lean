/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Local
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Extension of a split cubic pencil specified by its values over a finite field. -/
public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.Pencil
variable {k K : Type} [Field k] [Field K] {m : ℕ}

/-- Apply a field homomorphism to the two matrices and all lower-order coefficients. -/
@[expose] def mapCoefficients (P : Pencil k m) (ι : k →+* K) : Pencil K m where
  M₀ := P.M₀.map ι
  M₁ := P.M₁.map ι
  sym₀ := P.sym₀.map _
  sym₁ := P.sym₁.map _
  b i := MvPolynomial.map ι (P.b i)
  bquad i := (P.bquad i).map _
  C := MvPolynomial.map ι P.C
  cubic := P.cubic.map _

private def splitEquation (P : Pencil k m) : Poly k (m+2) :=
  let x (i : Fin m) := (X (i.castAdd 2) : Poly k (m+2))
  let t (i : Fin 2) := (X (i.natAdd m) : Poly k (m+2))
  let a (i j : Fin m) := t 0*MvPolynomial.C (P.M₀ i j)+t 1*MvPolynomial.C (P.M₁ i j)
  (∑ i,x i*∑ j,a i j*x j)+(∑ i,rename (Fin.natAdd m) (P.b i)*x i)+rename (Fin.natAdd m) P.C

private theorem splitEquation_homogeneous (P : Pencil k m) : P.splitEquation.IsHomogeneous 3 := by
  apply IsHomogeneous.add _ P.cubic.rename_isHomogeneous
  apply IsHomogeneous.add
  · have lin (i j : Fin m) : (X ((0:Fin 2).natAdd m)*MvPolynomial.C (P.M₀ i j)+
        X ((1:Fin 2).natAdd m)*MvPolynomial.C (P.M₁ i j) : Poly k (m+2)).IsHomogeneous 1 := by
      apply IsHomogeneous.add <;> rw [mul_comm] <;> exact isHomogeneous_C_mul_X _ _
    exact IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X k (i.castAdd 2)).mul
      (show (∑ j,(X ((0:Fin 2).natAdd m)*MvPolynomial.C (P.M₀ i j)+
        X ((1:Fin 2).natAdd m)*MvPolynomial.C (P.M₁ i j))*X (j.castAdd 2) : Poly k (m+2)).IsHomogeneous 2 from
        IsHomogeneous.sum _ _ _ fun j _ ↦ (lin i j).mul (isHomogeneous_X k _))
  · exact IsHomogeneous.sum _ _ _ fun i _ ↦ (P.bquad i).rename_isHomogeneous.mul (isHomogeneous_X k _)

private theorem eval_splitEquation (P : Pencil k m) (z : Vec k (m+2)) :
    eval z P.splitEquation=quad (P.matrix (back z)) (front z)+
      dot (fun i ↦ eval (back z) (P.b i)) (front z)+eval (back z) P.C := by
  simp [splitEquation,matrix,front,back,eval_rename,quad,dot,mulVec,dotProduct]
  rfl

/-- Three ground elements suffice to determine the homogeneous cubic. Its
split presentation then holds at every point of every extension field. -/
theorem splitModel_baseChange [Fintype k] (size : 3≤Fintype.card k) (P : Pencil k m)
    {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (val : ∀ z,eval z F=quad (P.matrix (back z)) (front z)+
      dot (fun i ↦ eval (back z) (P.b i)) (front z)+eval (back z) P.C)
    (ι : k →+* K) (z : Vec K (m+2)) :
    eval z (MvPolynomial.map ι F)=quad ((P.mapCoefficients ι).matrix (back z)) (front z)+
      dot (fun i ↦ eval (back z) ((P.mapCoefficients ι).b i)) (front z)+eval (back z) (P.mapCoefficients ι).C := by
  have eq : F=P.splitEquation := hom.funext_of_le_card P.splitEquation_homogeneous
    (fun x ↦ (val x).trans (P.eval_splitEquation x).symm) (by rw [Cardinal.mk_fintype]; exact_mod_cast size)
  have changeField : MvPolynomial.map ι P.splitEquation=(P.mapCoefficients ι).splitEquation := by
    simp [splitEquation,map_rename,mapCoefficients]
  rw [eq,changeField,eval_splitEquation]

theorem regular_mapCoefficients (P : Pencil k m) (reg : P.regular) (ι : k →+* K) :
    (P.mapCoefficients ι).regular := by
  obtain ⟨s,hs⟩ := reg
  refine ⟨extendVec ι s,?_⟩
  have mat : (P.mapCoefficients ι).matrix (extendVec ι s)=(P.matrix s).map ι := by
    ext i j
    change ι (s 0)*ι (P.M₀ i j)+ι (s 1)*ι (P.M₁ i j)=ι (s 0*P.M₀ i j+s 1*P.M₁ i j)
    rw [map_add,map_mul,map_mul]
  change ((P.mapCoefficients ι).matrix (extendVec ι s)).det≠0
  rw [mat,show ((P.matrix s).map ι).det=ι (P.matrix s).det from (ι.map_det _).symm]
  exact (map_ne_zero ι).mpr hs

end DimensionGrowth.Pencil

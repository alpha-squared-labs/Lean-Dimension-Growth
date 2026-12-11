/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPlane
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Equations of the two-endpoint normal plane in the original scalar,
shift and tangent-frequency parameters. -/
public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] {m : ℕ}

abbrev normalBaseArity (m : ℕ) := 2+((m+2)+m)

def normalParameter (a : Vec k 2) (h : Vec k (m+2)) (v : Vec k m) : Vec k (normalBaseArity m) :=
  Fin.append a (Fin.append h v)

local notation "p" => normalBaseArity m
local notation "N" => normalBaseArity m+4
private def aIx (m : ℕ) (i : Fin 2) : Fin (normalBaseArity m) := i.castAdd ((m+2)+m)
private def hIx (m : ℕ) (i : Fin (m+2)) : Fin (normalBaseArity m+4) := ((i.castAdd m).natAdd 2).castAdd 4
private def vIx (m : ℕ) (i : Fin m) : Fin (normalBaseArity m+4) := ((i.natAdd (m+2)).natAdd 2).castAdd 4
private def tIx (m : ℕ) (i : Fin 2) : Fin (normalBaseArity m+4) := (i.castAdd 2).natAdd (normalBaseArity m)

/-- The scalar and both translated determinants in the original pair coordinates. -/
def normalScalar (k : Type) [Field k] (m : ℕ) : Poly k (normalBaseArity m) := X (aIx m 0)+X (aIx m 1)
private def sigma (k : Type) [Field k] (m : ℕ) := rename (Fin.castAdd 4) (normalScalar k m)
private def rho (k : Type) [Field k] (m : ℕ) : Poly k (normalBaseArity m+4) :=
  X ((aIx m 1).castAdd 4)*X ((2:Fin 4).natAdd (normalBaseArity m))
private def u (k : Type) [Field k] (m : ℕ) := sigma k m*rho k m*(1-rho k m)
private def grad (F : Poly k (m+2)) (i : Fin (m+2)) := rename (hIx m) (pderiv i F)
private def tangentLinear (F : Poly k (m+2)) (P : Pencil k m) (i : Fin m) : Poly k N :=
  rename (tIx m) (P.b i)+X ((2:Fin 4).natAdd p)*(X (vIx m i)+u k m*grad F (i.castAdd 2))

def normalEndpointMask (P : Pencil k m) : Poly k N :=
  let D := (pencilPolynomial P).det
  let t (i : Fin 2) : Poly k N := X (tIx m i)
  let h (i : Fin 2) : Poly k N := X (hIx m (i.natAdd m))
  aeval (fun i ↦ t i-rho k m*h i) D * aeval (fun i ↦ t i+(1-rho k m)*h i) D

def normalPlanePolynomial (F : Poly k (m+2)) (P : Pencil k m) : Poly k N :=
  let y := tangentLinear F P
  let g := ∑ i, y i*∑ j,rename (tIx m) ((pencilPolynomial P).adjugate i j)*y j
  sigma k m*(rename (tIx m) P.C - MvPolynomial.C (4:k)⁻¹*X ((3:Fin 4).natAdd p)*g) +
    u k m*∑ i : Fin 2, grad F (i.natAdd m)*X (tIx m i)

/-- All polynomial degrees are bounded in terms of the pencil width alone. -/
theorem normalPlanePolynomial_degrees (P : Pencil k m) {F : Poly k (m+2)} (deg : F.totalDegree≤3) :
    let d := 6*m+30
    (normalScalar k m).totalDegree≤d ∧ (pencilPolynomial P).det.totalDegree≤d ∧
      (normalEndpointMask P).totalDegree≤d ∧ (normalPlanePolynomial F P).totalDegree≤d := by
  intro d
  have ds : (normalScalar k m).totalDegree≤1 := (totalDegree_add ..).trans (by simp)
  have dd : (pencilPolynomial P).det.totalDegree≤m := by simpa using totalDegree_det_le (entry_degree P)
  have da (i j : Fin m) : ((pencilPolynomial P).adjugate i j).totalDegree≤m := by
    cases m with
    | zero => exact i.elim0
    | succ q =>
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      apply (totalDegree_mul ..).trans
      have sign : ((-1:Poly k 2)^(j.val+i.val)).totalDegree=0 := by simpa using totalDegree_C (σ:=Fin 2) ((-1:k)^(j.val+i.val))
      rw [sign,zero_add]
      apply le_trans _ (Nat.le_succ q)
      simpa using totalDegree_det_le (M:=(pencilPolynomial P).submatrix j.succAbove i.succAbove)
        (fun a c ↦ entry_degree P (j.succAbove a) (i.succAbove c))
  have a : (sigma k m).totalDegree≤1 := (totalDegree_rename_le ..).trans ds
  have r : (rho k m).totalDegree≤2 := (totalDegree_mul ..).trans (by simp)
  have o : (1-rho k m).totalDegree≤2 := (totalDegree_sub ..).trans (max_le (by simp) r)
  have v : (u k m).totalDegree≤5 := (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add a r)) o)
  have g (i) : (grad F i).totalDegree≤2 := (totalDegree_rename_le ..).trans ((totalDegree_pderiv_le ..).trans (by omega))
  have y (i) : (tangentLinear F P i).totalDegree≤8 := (totalDegree_add ..).trans (max_le
    ((totalDegree_rename_le ..).trans ((P.bquad i).totalDegree_le.trans (by decide)))
    ((totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X _).le ((totalDegree_add ..).trans
      (max_le ((totalDegree_X _).le.trans (by decide)) ((totalDegree_mul ..).trans (Nat.add_le_add v (g _))))))))
  have shift (i : Fin 2) : (rho k m*X (hIx m (i.natAdd m))).totalDegree≤3 := (totalDegree_mul ..).trans (Nat.add_le_add r (totalDegree_X _).le)
  have other (i : Fin 2) : ((1-rho k m)*X (hIx m (i.natAdd m))).totalDegree≤3 := (totalDegree_mul ..).trans (Nat.add_le_add o (totalDegree_X _).le)
  have tangent : (∑ i,tangentLinear F P i*∑ j,rename (tIx m) ((pencilPolynomial P).adjugate i j)*tangentLinear F P j).totalDegree≤8+(m+8) :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (Nat.add_le_add (y i) (totalDegree_finsetSum_le fun j _ ↦
      (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_rename_le ..).trans (da i j)) (y j))))
  refine ⟨ds.trans (by omega),dd.trans (by omega),?_,?_⟩
  · apply (totalDegree_mul ..).trans
    have minus := totalDegree_aeval_le (pencilPolynomial P).det (D:=3) (fun i _ ↦ (totalDegree_sub ..).trans
      (max_le ((totalDegree_X (tIx m i)).le.trans (by decide)) (shift i)))
    have plus := totalDegree_aeval_le (pencilPolynomial P).det (D:=3) (fun i _ ↦ (totalDegree_add ..).trans
      (max_le ((totalDegree_X (tIx m i)).le.trans (by decide)) (other i)))
    exact (Nat.add_le_add minus plus).trans (by omega)
  · unfold normalPlanePolynomial
    apply (totalDegree_add ..).trans (max_le _ _)
    · apply (totalDegree_mul ..).trans ((Nat.add_le_add a ((totalDegree_sub ..).trans (max_le
        ((totalDegree_rename_le ..).trans (P.cubic.totalDegree_le.trans (show 3≤1+(8+(m+8)) by omega)))
        ((totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_mul ..).trans (by simp)) tangent))))).trans (by omega))
    · exact (totalDegree_mul ..).trans ((Nat.add_le_add v (totalDegree_finsetSum_le fun i _ ↦
        (totalDegree_mul ..).trans (Nat.add_le_add (g _) (totalDegree_X _).le))).trans (by omega))

end DimensionGrowth.Pencil

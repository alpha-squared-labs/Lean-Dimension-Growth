/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularTopSupport
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSpecializationFrame
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentBaseChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! The regular top-group support belongs to the same finite residue
pencil as the exponential sum. Its pointwise split equation extends as
a homogeneous polynomial identity before dimensions are computed. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.SixRegular
variable {k K : Type} [Field k] [Field K]

def pencilCoordinateFrame (P : Pencil k 6) : Frame k 8 := ⟨1,![P.M₀,P.M₁],P.b,P.C⟩

private theorem frame_member (P : Pencil k 6) (r : Fin 2) :
    (pencilCoordinateFrame P).member r=(![P.M₀,P.M₁] : Vec (Mat k 6) 2) r := by
  have sym : ((![P.M₀,P.M₁] : Vec (Mat k 6) 2) r).IsSymm := by fin_cases r <;> first | exact P.sym₀ | exact P.sym₁
  ext i j
  change (![P.M₀,P.M₁] r) (min i j) (max i j)= (![P.M₀,P.M₁] r) i j
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]; exact sym.apply _ _

private theorem equation_homogeneous {n : ℕ} (U : Frame k n)
    (b : ∀ i,(U.forms i).IsHomogeneous 2) (c : U.tail.IsHomogeneous 3) : U.equation.IsHomogeneous 3 := by
  apply IsHomogeneous.add _ c.rename_isHomogeneous
  apply IsHomogeneous.add
  · have lin (i j : Fin 6) : (X ((0:Fin 2).natAdd 6)*C (U.member 0 i j)+
        X ((1:Fin 2).natAdd 6)*C (U.member 1 i j) : Poly k 8).IsHomogeneous 1 := by
      apply IsHomogeneous.add <;> rw [mul_comm] <;> exact isHomogeneous_C_mul_X _ _
    exact IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X k (i.castAdd 2)).mul
      (show (∑ j,(X ((0:Fin 2).natAdd 6)*C (U.member 0 i j)+X ((1:Fin 2).natAdd 6)*C (U.member 1 i j))*X (j.castAdd 2) : Poly k 8).IsHomogeneous 2 from
        IsHomogeneous.sum _ _ _ fun j _ ↦ (lin i j).mul (isHomogeneous_X k _))
  · exact IsHomogeneous.sum _ _ _ fun i _ ↦ (b i).rename_isHomogeneous.mul (isHomogeneous_X k _)

private theorem equation_map {n : ℕ} (U : Frame k n) (ι : k →+* K) :
    MvPolynomial.map ι U.equation=(U.change ι).equation := by
  simp [Frame.equation,map_rename,Frame.change,Frame.member]

/-- Extend all coefficients of the same split six-variable pencil. -/
def geometricPencil (P : Pencil k 6) : Pencil (Alg k) 6 :=
  let U := (pencilCoordinateFrame P).change (algebraMap k (Alg k))
  U.pencil (fun i ↦ (P.bquad i).map _) (P.cubic.map _)

theorem geometricPencil_matrix (P : Pencil k 6) (t : Vec (Alg k) 2) :
    (geometricPencil P).matrix t=MovingEightPair.geometricMember P t := by
  let ι := algebraMap k (Alg k)
  have member (i : Fin 2) : ((pencilCoordinateFrame P).change ι).member i=((pencilCoordinateFrame P).member i).map ι := rfl
  change t 0 • ((pencilCoordinateFrame P).change ι).member 0+t 1 • ((pencilCoordinateFrame P).change ι).member 1=_
  rw [member,member,frame_member,frame_member]
  rfl

/-- A homogeneous cubic presented by the pencil at all ground points
has the stated equation on every geometric point whenever the ground
field has at least three elements. -/
theorem splitModel_geometric [Fintype k] (size : 3≤Fintype.card k) (P : Pencil k 6) {F : Poly k 8}
    (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) :
    ∀ x t,eval (Fin.append x t) (geometric F)=quad ((geometricPencil P).matrix t) x+
      dot (fun i ↦ eval t ((geometricPencil P).b i)) x+eval t (geometricPencil P).C := by
  let U := pencilCoordinateFrame P
  have eq : F=U.equation := by
    apply hom.funext_of_le_card (equation_homogeneous U P.bquad P.cubic) _ (by rw [Cardinal.mk_fintype]; exact_mod_cast size)
    intro z
    let x := front (m:=6) (n:=2) z
    let t := back (m:=6) (n:=2) z
    have decomp : Fin.append x t=z := Fin.append_castAdd_natAdd
    rw [←decomp,model,decomp,U.equation_eval]
    change quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C=
      quad (U.matrixAt t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C
    rw [show U.matrixAt t=P.matrix t by rw [Frame.matrixAt,frame_member,frame_member]; rfl]
  let ι := algebraMap k (Alg k)
  rw [eq,geometric,equation_map]
  intro x t
  rw [Frame.equation_eval]
  have coord := (splitEndpointCoordinates (Alg k) 6 2).apply_symm_apply (x,t)
  change splitEndpointCoordinates (Alg k) 6 2 (Fin.append x t)=(x,t) at coord
  simp only [coord]
  rfl

/-- At the given finite residue field a single pair in its prescribed
eight-point grid gives a geometric codimension-six chart valid for
every original displacement and frequency. Outside it at most two
geometric scales have constant completed-square phase. -/
theorem regularTop_residueSupport [Fintype k] [NeZero (2:Alg k)] [NeZero (3:Alg k)]
    (P : Pencil k 6) {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (reg : P.regular) (rank : ∀ s,s≠0 → 3≤(MovingEightPair.geometricMember P s).rank)
    (G : Finset k) (size : 8≤G.card) :
    let ι := algebraMap k (Alg k)
    ∃ t u : Vec k 2,(∀ i,t i∈G) ∧ (∀ i,u i∈G) ∧
      ∃ S : Set (Vec (Alg k) 16),complexity S 23 ∧ codimAtLeast S 6 ∧
        S=(topRegularChart (geometricPencil P) (geometric F) (extendVec ι t) (extendVec ι u)).carrier ∧
        ∀ h w : Vec k 8,¬geomGrid S (Fin.append h w) →
          (constantPhaseScales (geometricPencil P) (geometric F) (extendVec ι h) (extendVec ι w)).encard≤2 := by
  intro ι
  obtain ⟨t,u,tg,ug,dt,du,ind⟩ := regularDirections_grid P reg G size
  have det (s : Vec k 2) : ((geometricPencil P).matrix (extendVec ι s)).det=ι (P.matrix s).det := by
    rw [geometricPencil_matrix,ι.map_det]
    congr 1
    ext i j
    change ι (s 0)*ι (P.M₀ i j)+ι (s 1)*ι (P.M₁ i j)=ι (s 0*P.M₀ i j+s 1*P.M₁ i j)
    rw [map_add,map_mul,map_mul]
  let a := extendVec ι t
  let b := extendVec ι u
  have da : ((geometricPencil P).matrix a).det≠0 := (det t) ▸ (map_ne_zero ι).mpr dt
  have db : ((geometricPencil P).matrix b).det≠0 := (det u) ▸ (map_ne_zero ι).mpr du
  have independent : a 0*b 1-a 1*b 0≠0 := by simpa [a,b,extendVec] using (map_ne_zero ι).mpr ind
  have geoRank : (geometricPencil P).minRank 3 := fun s ns ↦ (geometricPencil_matrix P s) ▸ rank s ns
  have fieldSize : 3≤Fintype.card k := by have := G.card_le_univ; omega
  have geo := splitModel_geometric fieldSize P hom model
  let V := topRegularChart (geometricPencil P) (geometric F) a b
  refine ⟨t,u,tg,ug,V.carrier,Chart.complexity_carrier (topRegularChart_bounded _ _ (hom.map _) a b),
    topRegularChart_codimension _ (hom.map _) geo geoRank a b da db independent,rfl,?_⟩
  intro h w away
  have append : extendVec ι (Fin.append h w)=Fin.append (extendVec ι h) (extendVec ι w) := by
    funext i
    cases i using Fin.addCases (m:=8) (n:=8) <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  apply constantPhaseScales_count _ _ a b da db _ _
  intro on
  exact away (by change extendVec ι (Fin.append h w)∈V.carrier; rwa [append])

end DimensionGrowth.SixRegular

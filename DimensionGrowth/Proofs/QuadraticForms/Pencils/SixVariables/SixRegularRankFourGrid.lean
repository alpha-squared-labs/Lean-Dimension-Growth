/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingularSupport
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayGridSupport
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! The quadratic and linear tests for a full rank-four ray descend to
the original frequency grid, together with both displacement equations. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixRegular

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]

theorem flatRankFour_grid (card : 3≤Fintype.card k) (F : Poly k 8) (hom : F.IsHomogeneous 3)
    (P : Pencil k 6) (reg : P.regular)
    (model : ∀ z,eval z F=quad (P.matrix (back (m:=6) z)) (front (n:=2) z)+dot (fun i ↦ eval (back (m:=6) z) (P.b i)) (front (n:=2) z)+eval (back (m:=6) z) P.C)
    (q : Vec k 2) (nq : q≠0) (rank : (P.matrix q).rank=4) (b : Vec k 6) :
    ∃ T : Set (Vec (Alg k) 16), complexity T (28+291+28*291) ∧ codimAtLeast T 6 ∧
    ∀ (h w : Vec k 8) (d y : Vec k 6),q 0*h 7-q 1*h 6≠0 →
      (P.matrix q) *ᵥ d=front (n:=2) (gradientAt F h) → (P.matrix q) *ᵥ y=front (n:=2) w →
      quad (P.matrix q) y=0 → dot (back (m:=6) w) q-dot b (front (n:=2) w)/2=0 →
      geomGrid T (Fin.append h w) := by
  let ι := algebraMap k (Alg k)
  let E := P.mapCoefficients ι
  let q' := extendVec ι q
  let A := P.matrix q
  let A' := E.matrix q'
  have mat : A'=A.map ι := Pencil.matrix_map_direction P ι q
  have geomRank : A'.rank=4 := by
    rw [mat,←rank]
    apply eq_of_forall_le_iff
    intro r
    have det (a b : Fin r ↪ Fin 6) : ((A.map ι).submatrix a b).det=ι ((A.submatrix a b).det) := (ι.map_det _).symm
    rw [flagFrame_rank_iff_minor,flagFrame_rank_iff_minor]
    simp only [det,map_ne_zero]
    rfl
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  have split (x : Vec (Alg k) 6) (t : Vec (Alg k) 2) := P.splitModel_baseChange card hom model ι (Fin.append x t)
  have head {m n : ℕ} {K : Type} (x : Vec K m) (t : Vec K n) : front (n:=n) (Fin.append x t)=x := funext (Fin.append_left x t)
  have tail {m n : ℕ} {K : Type} (x : Vec K m) (t : Vec K n) : back (m:=m) (Fin.append x t)=t := funext (Fin.append_right x t)
  simp only [head,tail] at split
  have nz : q'≠0 := fun zero ↦ nq (funext fun i ↦ ι.injective (by simpa [q',extendVec] using congrFun zero i))
  let T := {z : Vec (Alg k) 16 | front (n:=8) z∈flatRayShifts (geometric F) E q' ∧
      back (m:=8) z∈flatRayFrequencies A' q' (extendVec ι b)}
  obtain ⟨cap,dim⟩ := flatRayJoint_rankFour (geometric F) (hom.map ι) E (P.regular_mapCoefficients reg ι)
    q' nz geomRank (extendVec ι b) split
  refine ⟨T,cap,dim,?_⟩
  intro h w d y apart gd vy iso line
  have mv (u : Vec k 6) : A' *ᵥ extendVec ι u=extendVec ι (A *ᵥ u) := by
    rw [mat]
    funext i
    exact (ι.map_mulVec A u i).symm
  have mapdot {s : ℕ} (v l : Vec k s) : dot (extendVec ι v) (extendVec ι l)=ι (dot v l) := by simp [dot,extendVec,map_sum,map_mul]
  have grad : gradientAt (geometric F) (extendVec ι h)=extendVec ι (gradientAt F h) := by
    funext i
    change eval (extendVec ι h) (pderiv i (MvPolynomial.map ι F))=ι (eval h (pderiv i F))
    rw [pderiv_map,MvPolynomial.map_eval]; rfl
  have pair : extendVec ι (Fin.append h w)=Fin.append (extendVec ι h) (extendVec ι w) := by
    funext i; cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  change front (n:=8) (extendVec ι (Fin.append h w))∈_ ∧ back (m:=8) (extendVec ι (Fin.append h w))∈_
  rw [pair,head,tail]
  refine ⟨⟨(show _=ι (q 0*h 7-q 1*h 6) by rw [map_sub,map_mul,map_mul]) ▸ ((map_ne_zero ι).mpr apart),?_⟩,⟨⟨extendVec ι y,?_,?_⟩,?_⟩⟩
  · intro a radical
    rw [grad]
    change extendVec ι (front (n:=2) (gradientAt F h)) ⬝ᵥ a=0
    have sym : A'.IsSymm := (E.sym₀.smul _).add (E.sym₁.smul _)
    rw [←gd,←mv,dotProduct_comm,sym.dotProduct_mulVec_comm (x:=a) (y:=extendVec ι d),radical,dotProduct_zero]
  · exact (mv y).trans (congrArg (extendVec ι) vy)
  · change dot (extendVec ι y) (A' *ᵥ extendVec ι y)=0
    rw [mv,mapdot,show dot y (A *ᵥ y)=0 from iso,map_zero]
  · change dot (extendVec ι (back (m:=6) w)) (extendVec ι q)=dot (extendVec ι b) (extendVec ι (front (n:=2) w))/2
    rw [mapdot,mapdot]
    simpa only [map_div₀,map_ofNat] using congrArg ι (sub_eq_zero.mp line)

end DimensionGrowth.SixRegular

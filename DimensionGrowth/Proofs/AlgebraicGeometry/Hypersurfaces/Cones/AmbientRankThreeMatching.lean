/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientRankThreeScroll
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollBasisChanges

/-! A common binary block for the two symmetric presentations.
Adjoining one skew coordinate gives two surjections onto all binary
matrices, each with determinant Q+t². Restriction to t=0 removes the
transpose ambiguity without changing any original radical direction. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.ScrollMinorPresentation

variable {k : Type} [Field k] {n : ℕ} {J₁ J₂ : Ideal (Poly k n)} {Q : Poly k n}

private def skew (k : Type) [Field k] : Mat k 2 := !![0,1;-1,0]

private def skewExtension (M : ScrollMinorPresentation J₁ Q) : (Vec k n × k) →ₗ[k] Mat k 2 :=
  (M.blockMap.comp (LinearMap.fst k (Vec k n) k)) + (LinearMap.snd k (Vec k n) k).smulRight (skew k)

private theorem offDiagonal (M : ScrollMinorPresentation J₁ Q) (sym : M.topRow 1=M.bottomRow 0) (x : Vec k n) :
    M.blockMap x 0 1=M.blockMap x 1 0 := by
  rw [blockMap_apply,blockMap_apply]
  exact congrArg (eval x) sym

private theorem extensionDet (M : ScrollMinorPresentation J₁ Q) (sym : M.topRow 1=M.bottomRow 0) (x : Vec k n × k) :
    (skewExtension M x).det=eval x.1 Q+x.2^2 := by
  change (M.blockMap x.1+x.2 • skew k).det=_
  rw [←M.blockMap_det x.1]
  simp only [Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simp [skew,M.offDiagonal sym]
  ring

private theorem filled_symmetricBlock (M : ScrollMinorPresentation J₁ Q)
    (sym : M.topRow 1=M.bottomRow 0) (r : ℕ) (e : Vec k (r+3) ≃ₗ[k] Vec k n)
    (frame : ∀ (x : Vec k r) (a b d : k), let z := e (Fin.append x ![a,b,d])
      eval z (M.topRow 0)=a ∧ eval z (M.topRow 1)=b ∧ eval z (M.bottomRow 1)=d) (a b d : k) :
    ∃ z, M.blockMap z=!![a,b;b,d] := by
  let z := e (Fin.append 0 ![a,b,d])
  obtain ⟨ha,hb,hd⟩ := frame 0 a b d
  refine ⟨z,?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact (M.blockMap_apply ..).trans ha
  · exact (M.blockMap_apply ..).trans hb
  · exact ((M.offDiagonal sym z).symm.trans (M.blockMap_apply ..)).trans hb
  · exact (M.blockMap_apply ..).trans hd

private theorem extensionSurjective [CharZero k] (M : ScrollMinorPresentation J₁ Q)
    (filled : ∀ a b d : k, ∃ x, M.blockMap x=!![a,b;b,d]) : Function.Surjective (skewExtension M) := by
  intro A
  obtain ⟨x,value⟩ := filled (A 0 0) ((A 0 1+A 1 0)/2) (A 1 1)
  refine ⟨(x,(A 0 1-A 1 0)/2),?_⟩
  change M.blockMap x+((A 0 1-A 1 0)/2) • skew k=A
  rw [value]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew] <;> ring

/-- On the original coordinates the two symmetric presentations
differ by left and right invertible binary matrices with determinant
product one. The second block can therefore be reframed to equal the
first, retaining the original quadric as its exact minor. -/
theorem rankThree_blocks [IsAlgClosed k] [CharZero k] (L : ScrollMinorPresentation J₁ Q)
    (R : ScrollMinorPresentation J₂ Q) (hom : Q.IsHomogeneous 2) (irr : Irreducible Q) (rank : effective Q=3) :
    ∃ (M : ScrollMinorPresentation J₁ Q) (N : ScrollMinorPresentation J₂ Q) (r : ℕ)
      (e : Vec k (r+3) ≃ₗ[k] Vec k n) (U V : Mat k 2),
      M.topRow 1=M.bottomRow 0 ∧ N.topRow 1=N.bottomRow 0 ∧
      (∀ (x : Vec k r) (a b d : k), let z := e (Fin.append x ![a,b,d])
        eval z (M.topRow 0)=a ∧ eval z (M.topRow 1)=b ∧ eval z (M.bottomRow 1)=d) ∧
      IsUnit U ∧ IsUnit V ∧ U.det*V.det=1 ∧ ∀ x, N.blockMap x=U*M.blockMap x*V := by
  obtain ⟨M,r,e,symM,frameM⟩ := L.rankThree_symmetricFrame hom irr rank
  obtain ⟨N,s,f,symN,frameN⟩ := R.rankThree_symmetricFrame hom irr rank
  have filled := M.filled_symmetricBlock symM r e frameM
  obtain ⟨swap,U,V,u,v,matchBlocks⟩ := SplitQuadric.equalDeterminantFrames _ _
    (M.extensionSurjective filled) (N.extensionSurjective (N.filled_symmetricBlock symN s f frameN))
    (fun x ↦ (M.extensionDet symM x).trans (N.extensionDet symN x).symm)
  have symmetric (x : Vec k n) : (M.blockMap x)ᵀ=M.blockMap x := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact (M.offDiagonal symM x).symm
    · exact M.offDiagonal symM x
    · rfl
  have actual (x : Vec k n) : N.blockMap x=U*M.blockMap x*V := by
    have agree := matchBlocks (x,0)
    cases swap <;> simpa [skewExtension,symmetric] using agree
  have product : U.det*V.det=1 := by
    obtain ⟨x,hx⟩ := filled 1 0 1
    have idM : M.blockMap x=1 := hx.trans (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    have det := (N.blockMap_det x).trans (M.blockMap_det x).symm
    simpa only [actual,idM,mul_one,Matrix.det_mul,Matrix.det_one] using det
  exact ⟨M,N,r,e,U,V,symM,symN,frameM,u,v,product,actual⟩

/-- In one frame retaining the radical of the original quadric, the
two actual scroll matrices have the identical symmetric first block.
Both keep their third columns as linear forms and their chart ideals. -/
theorem rankThree_reframe [IsAlgClosed k] [CharZero k] (L : ScrollMinorPresentation J₁ Q)
    (R : ScrollMinorPresentation J₂ Q) (hom : Q.IsHomogeneous 2) (irr : Irreducible Q) (rank : effective Q=3) :
    ∃ (M : ScrollMinorPresentation J₁ Q) (N : ScrollMinorPresentation J₂ Q) (r : ℕ)
      (e : Vec k (r+3) ≃ₗ[k] Vec k n),
      (∀ z, N.blockMap z=M.blockMap z) ∧ M.topRow 1=M.bottomRow 0 ∧
      ∀ (x : Vec k r) (a b d : k), let z := e (Fin.append x ![a,b,d])
        eval z (M.topRow 0)=a ∧ eval z (M.topRow 1)=b ∧ eval z (M.bottomRow 1)=d := by
  obtain ⟨M,N,r,e,U,V,sym,_,frame,_,_,det,agree⟩ := L.rankThree_blocks R hom irr rank
  obtain ⟨P,T,hP,hT,same,_⟩ := M.reframe_of_blockEq N U V det agree
  exact ⟨M,(N.changeBlockRows P hP).changeBlockColumns T hT,r,e,same,sym,frame⟩

end DimensionGrowth.ScrollMinorPresentation

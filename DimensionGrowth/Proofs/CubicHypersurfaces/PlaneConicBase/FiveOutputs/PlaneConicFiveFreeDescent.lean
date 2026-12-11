/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveHyperplane
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveFreeSection
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars

/-! Translation in a section vertex preserves the ternary conic, as can
be seen by varying its free coefficient. The only possible additional
normal translations lie in the radical and must preserve the residual
modulo a scalar multiple of the conic. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

private theorem conic_translation_radical (A : Mat k 3) (sym : A.IsSymm) (z : Vec k 3)
    (transl : ∀ y,quad A (y+z)=quad A y) : A*ᵥz=0 := by
  have zero : quad A z=0 := by simpa [quad,dot] using transl 0
  have diag : z ⬝ᵥ A*ᵥz=0 := zero
  have killed (y : Vec k 3) : y ⬝ᵥ A*ᵥz=0 := by
    have eq := transl y
    change (y+z) ⬝ᵥ A*ᵥ(y+z)=y ⬝ᵥ A*ᵥy at eq
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,diag,
      sym.dotProduct_mulVec_comm (x:=z) (y:=y)] at eq
    linear_combination eq/2
  funext j
  simpa using killed (Pi.single j 1)

/-- A translation of the restricted residual by a direction in the
conic radical can compensate for a change in the free conic coefficient.
This predicate says exactly that only the trivial pair can do so. -/
@[expose] def planeConicNoRadicalTranslation (A : Mat k 3) (G : Poly k 4) : Prop :=
  ∀ (z : Vec k 3) (c : k),A*ᵥz=0 →
    (∀ y : Vec k 3,c*quad A y+eval (Fin.cons 0 (y+z)) G=eval (Fin.cons 0 y) G) → z=0 ∧ c=0

/-- Full rank rules out all such compensated translations, for every
quaternary residual cubic. -/
theorem planeConicNoRadicalTranslation_of_rank (A : Mat k 3) (sym : A.IsSymm) (full : 3≤A.rank)
    (G : Poly k 4) : planeConicNoRadicalTranslation A G := by
  have rk := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rk
  have ker : A.mulVecLin.ker=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have inj := LinearMap.ker_eq_bot.mp ker
  have active : ∃ y,quad A y≠0 := by
    by_contra! vanish
    let z : Vec k 3 := Pi.single 0 1
    have kill := conic_translation_radical A sym z fun y ↦ (vanish _).trans (vanish _).symm
    have hz := inj ((show A.mulVecLin z=0 from kill).trans (map_zero _).symm)
    have eq : (1:k)=0 := by simpa [z] using congrFun hz 0
    exact one_ne_zero eq
  intro z c zero comp
  have hz := inj ((show A.mulVecLin z=0 from zero).trans (map_zero _).symm)
  obtain ⟨y,off⟩ := active
  have prod : c*quad A y=0 := by simpa [hz] using comp y
  exact ⟨hz,(mul_eq_zero.mp prod).resolve_right off⟩

/-- In the marked hyperplane, every additional vertex direction is
precisely a compensated translation in the conic radical. -/
theorem planeConicFive_sectionVertex_iff (F : Poly k n) (A : Mat k 3) (sym : A.IsSymm) (G : Poly k 4)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (H : Submodule k (Vec k n)) (dim : finrank k H+1=n) (cut : ∀ x,x∈H ↔ (L x).2 0=0) (v : Vec k n) :
    v∈sectionVertexSpace F H ↔ v∈H ∧ A*ᵥFin.tail (L v).2=0 ∧ ∀ y : Vec k 3,
      (L v).1 0*quad A y+eval (Fin.cons 0 (y+Fin.tail (L v).2)) G=eval (Fin.cons 0 y) G := by
  let z := Fin.tail (L v).2
  let c := (L v).1 0
  have sectionValue (w : Vec k n) (hw : w∈H) : eval w F=(L w).1 0*quad A (Fin.tail (L w).2)+eval (L w).2 G := by
    rw [form]
    simp [planeConicFiveValues,dot,Fin.sum_univ_succ,(cut w).mp hw]
  have withHead (w : Vec k n) (hw : w∈H) : Fin.cons 0 (Fin.tail (L w).2)=(L w).2 := by
    rw [←(cut w).mp hw,Fin.cons_self_tail]
  have tailSum (x y : Vec k n) : Fin.tail (L (x+y)).2=Fin.tail (L x).2+Fin.tail (L y).2 := by rw [map_add];rfl
  constructor
  · intro mem
    have vh := mem.1
    have changeValue := (sectionVertex_invariant F H dim).2.2
    have shift (y : Vec k 3) (t : k) :
        (t+c)*quad A (y+z)+eval (Fin.cons 0 (y+z)) G=t*quad A y+eval (Fin.cons 0 y) G := by
      obtain ⟨x,hx⟩ := sur (Pi.single 0 t,Fin.cons 0 y)
      have xh := (cut x).mpr (by rw [hx];rfl)
      have sumH := H.add_mem xh vh
      have eq := changeValue x xh v mem
      rw [sectionValue _ sumH,←withHead (x+v) sumH,Fin.tail_cons,tailSum,map_add,hx,sectionValue _ xh,hx] at eq
      simpa [c,z] using eq
    have keep (y : Vec k 3) : quad A (y+z)=quad A y := by linear_combination shift y 1-shift y 0
    refine ⟨vh,conic_translation_radical A sym z keep,fun y ↦ ?_⟩
    simpa [keep] using shift y 0
  · rintro ⟨vh,rad,res⟩
    have rq : A*ᵥz=0 := rad
    have keep (y : Vec k 3) : quad A (y+z)=quad A y := by
      change (y+z) ⬝ᵥ A*ᵥ(y+z)=y ⬝ᵥ A*ᵥy
      rw [mulVec_add,rq,add_zero,add_dotProduct,sym.dotProduct_mulVec_comm (x:=z) (y:=y),rq,dotProduct_zero,add_zero]
    have una (x : Vec k n) (hx : x∈H) : eval (x+v) F=eval x F := by
      rw [sectionValue _ (H.add_mem hx vh),←withHead (x+v) (H.add_mem hx vh),Fin.tail_cons,tailSum,sectionValue _ hx]
      let y := Fin.tail (L x).2
      change (L (x+v)).1 0*quad A (y+z)+eval (Fin.cons 0 (y+z)) G=(L x).1 0*quad A y+eval (L x).2 G
      rw [keep,map_add,←withHead x hx]
      have eq := res y
      change c*quad A y+eval (Fin.cons 0 (y+z)) G=eval (Fin.cons 0 y) G at eq
      change ((L x).1 0+c)*quad A y+eval (Fin.cons 0 (y+z)) G=(L x).1 0*quad A y+eval (Fin.cons 0 y) G
      linear_combination eq
    refine ⟨vh,fun x hx ↦ ?_⟩
    obtain ⟨f,values,slope⟩ := affineLine_polar_evaluation F x v
    have all (m : ℕ) : f.eval (m:k)=f.eval 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [←ih,values,values,Nat.cast_succ,add_smul,one_smul,←add_assoc]
        exact una _ (H.add_mem hx (H.smul_mem _ vh))
    have constant : f=Polynomial.C (f.eval 0) := by
      apply Polynomial.eq_of_infinite_eval_eq _ _
      apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=k))).mono
      rintro _ ⟨m,rfl⟩
      simpa using all m
    have flat : f.derivative=0 := (congrArg Polynomial.derivative constant).trans (by simp)
    simpa [flat] using (slope 0).symm

/-- If the restricted residual admits no compensated conic-radical
translation, the full geometric free space equals the extension of the
original vertex of the distinguished rational hyperplane section. -/
theorem planeConicFive_freeDescent_of_noRadicalTranslation {K : Type} [Field K] [CharZero K] {r : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic r)
    (A : Mat (Alg K) 3) (sym : A.IsSymm) (G : Poly (Alg K) 4)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (rigid : planeConicNoRadicalTranslation A G) :
    ∃ H : Submodule K (Vec K n),finrank K H+1=n ∧ (∀ x,x∈baseSpace H ↔ (L x).2 0=0) ∧
      ∀ v,v∈baseSpace (sectionVertexSpace F H) ↔ (L v).1 0=0 ∧ (L v).2=0 := by
  obtain ⟨H,dim,cut,_,_⟩ := planeConicFive_groundHyperplane F hom shape A G L sur form
  refine ⟨H,dim,cut,fun v ↦ ?_⟩
  rw [sectionVertex_baseChange F hom,planeConicFive_sectionVertex_iff _ A sym G L sur form (baseSpace H)
    (by rwa [baseSpace_finrank]) cut]
  constructor
  · rintro ⟨mem,rad,res⟩
    obtain ⟨tail,co⟩ := rigid (Fin.tail (L v).2) ((L v).1 0) rad res
    refine ⟨co,funext fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => exact (cut _).mp mem
    | succ j => exact congrFun tail j
  · rintro ⟨co,norm⟩
    refine ⟨(cut _).mpr (congrFun norm 0),?_,?_⟩
    · rw [norm,show Fin.tail (0 : Vec (Alg K) 4)=0 from rfl,mulVec_zero]
    · simp [co,norm,show Fin.tail (0 : Vec (Alg K) 4)=0 from rfl]

/-- Every smooth ternary conic in `Claim.skewLinesOrConic` has a descended free space in the
original dimension. It is the vertex of its intrinsic rational section. -/
theorem planeConicFive_rankThree_rationalFree {K : Type} [Field K] [CharZero K]
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic 3) :
    ∃ H : Submodule K (Vec K n),finrank K H+1=n ∧ rationalPlaneConicFiveFree F (sectionVertexSpace F H) ∧
      finrank K (sectionVertexSpace F H)+5=n := by
  obtain ⟨M,model,conic⟩ := shape
  obtain ⟨A,G,sym,full,_,L,sur,form⟩ := planeConicFive_presentation _ M model conic
  obtain ⟨H,dim,_,free⟩ := planeConicFive_freeDescent_of_noRadicalTranslation F hom ⟨M,model,conic⟩ A sym G L sur form
    (planeConicNoRadicalTranslation_of_rank A sym full G)
  have rational : rationalPlaneConicFiveFree F (sectionVertexSpace F H) := ⟨A,G,L,sur,form,free⟩
  exact ⟨H,dim,rational,(planeConicFive_freeInvariant F _ rational).1⟩

end DimensionGrowth

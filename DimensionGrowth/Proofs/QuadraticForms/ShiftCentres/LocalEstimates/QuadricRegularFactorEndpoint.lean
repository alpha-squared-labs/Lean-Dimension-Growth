/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularFactorCoordinates
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularFactorRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! In the split exceptional block the common zero condition and the
normal endpoint mask both come from the original marked pair. -/

public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.QuadricRegularFactor

variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
private theorem polar_on_normal [NeZero (2:k)] [NeZero (3:k)] (F : Poly k (7+3)) (hom : F.IsHomogeneous 3)
    (M : Mat k 7) (B : Fin 7 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) (c : Vec k 7) (t : Vec k 3) :
    eval (Fin.append (0 : Vec k 7) t) (polar F (Fin.append c (0 : Vec k 3)))=c ⬝ᵥ quadricZeroCentreOutputs B t := by
  let z := Fin.append (0 : Vec k 7) t
  let a := Fin.append c (0 : Vec k 3)
  have plus : z+a=Fin.append c t := by
    funext j;cases j using Fin.addCases (m:=7) (n:=3) <;> simp [z,a,-Fin.natAdd_eq_addNat]
  have minus : z-a=Fin.append (-c) t := by
    funext j;cases j using Fin.addCases (m:=7) (n:=3) <;> simp [z,a,-Fin.natAdd_eq_addNat]
  have bz : quadricZeroCentreOutputs B 0=0 := funext fun i ↦ by
    change eval 0 (B i)=0;simpa using (bh i).eval_smul (0:k) 0
  have z0 : Fin.append (0 : Vec k 7) (0 : Vec k 3)=0 := by
    funext j;cases j using Fin.addCases (m:=7) (n:=3) <;> simp [-Fin.natAdd_eq_addNat]
  have cz : C 0=0 := by
    have ground := model (0 : Vec k 7) 0
    rw [z0,show eval 0 F=0 from (by simpa using hom.eval_smul (0:k) 0)] at ground
    simpa [quadricZeroCentreModel,dot] using ground.symm
  have av : eval a F=0 := by
    change eval (Fin.append c 0) F=0
    rw [model];simp [quadricZeroCentreModel,bz,cz,dot]
  have dif := MovingEightPair.cubic_direction_difference hom z a
  rw [plus,minus,model,model,av,zero_add,←eval_polar_eq_dot_gradient] at dif
  change t 0*(c ⬝ᵥ M *ᵥ c)+quadricZeroCentreOutputs B t ⬝ᵥ c+C t -
      (t 0*((-c) ⬝ᵥ M *ᵥ (-c))+quadricZeroCentreOutputs B t ⬝ᵥ (-c)+C t) = 2*eval z (polar F a) at dif
  rw [Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg,dotProduct_neg] at dif
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  rw [dotProduct_comm c]
  linear_combination -dif

omit [Fintype k] in
private theorem append_parts (x : Vec k 7) (t : Vec k 3) :
    Fin.append x t=Fin.append x (0 : Vec k 3)+Fin.append (0 : Vec k 7) t := by
  funext j;cases j using Fin.addCases (m:=7) (n:=3) <;> simp [-Fin.natAdd_eq_addNat]

omit [Fintype k] in
private theorem extend_parts (x : Vec k 7) (t : Vec k 3) :
    extendVec (algebraMap k (Alg k)) (Fin.append x t)=
      extendVec (algebraMap k (Alg k)) (Fin.append x (0 : Vec k 3)) +
      extendVec (algebraMap k (Alg k)) (Fin.append (0 : Vec k 7) t) := by
  conv_lhs => rw [append_parts x t]
  funext j;exact map_add .. 

private theorem ground_normal (J : Submodule (Alg k) (Vec (Alg k) (7+3)))
    (dim : finrank (Alg k) J+1=10)
    (stable : ∀ σ : Alg k ≃ₐ[k] Alg k, extendVec (n:=7+3) σ.toRingHom '' (J : Set _)= (J : Set _))
    (tang : ∀ x : Vec k 7, extendVec (algebraMap k (Alg k)) (Fin.append x (0 : Vec k 3)) ∈ J) :
    ∃ l : Dual k (Vec k 3), l≠0 ∧ ∀ t, l t=0 ↔
      extendVec (algebraMap k (Alg k)) (Fin.append (0 : Vec k 7) t)∈J := by
  let T := planeFieldPoints k J
  have desc : baseSpace T=J := baseSpace_of_galoisStable J stable
  have td : finrank k T + 1=10 := by rw [←baseSpace_finrank,desc,dim]
  have proper : T≠⊤ := by rintro h;rw [h,finrank_top,finrank_fin_fun] at td;omega
  obtain ⟨f,nf,inside⟩ := T.exists_le_ker_of_lt_top proper.lt_top
  have kd := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  rw [finrank_fin_fun] at kd
  have eq : T=f.ker := Submodule.eq_of_le_of_finrank_eq inside (by omega)
  let lift : Vec k 3 →ₗ[k] Vec k (7+3) := LinearMap.pi (Fin.append
    (fun _ : Fin 7 ↦ (0 : Dual k (Vec k 3))) (fun j : Fin 3 ↦ LinearMap.proj j))
  have liftV (t) : lift t=Fin.append (0 : Vec k 7) t := by
    funext j; cases j using Fin.addCases (m:=7) (n:=3) <;> simp [lift,-Fin.natAdd_eq_addNat]
  let l := f.comp lift
  have val (t) : l t=f (Fin.append (0 : Vec k 7) t) := congrArg f (liftV t)
  have nl : l≠0 := by
    intro zero
    apply nf
    apply LinearMap.ext
    intro y
    let d := front (m:=7) (n:=3) y
    let p := back (m:=7) (n:=3) y
    have hd : f (Fin.append d (0 : Vec k 3))=0 := inside (tang d)
    have hp : f (Fin.append (0 : Vec k 7) p)=0 := (val p).symm.trans (DFunLike.congr_fun zero p)
    rw [←show Fin.append d p=y from Fin.append_castAdd_natAdd,append_parts,map_add,hd,hp,add_zero]
    rfl
  refine ⟨l,nl,fun t ↦ ?_⟩
  rw [val]
  change Fin.append (0 : Vec k 7) t ∈ f.ker ↔ Fin.append (0 : Vec k 7) t ∈ T
  rw [eq]

/-- The descended equations of the two marked factors, the quotient
of the radical outputs, and the original endpoint cylinder. -/
theorem split_factor_coordinates [NeZero (2:k)] [NeZero (3:k)] (size : 3<Fintype.card k)
    (F : Poly k (7+3)) (cub : F.IsHomogeneous 3) (full : effective F=10)
    (M : Mat k 7) (sym : M.IsSymm) (rk : M.rank=4) (B : Fin 7 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (A S H : Submodule (Alg k) (Vec (Alg k) (7+3))) (sh : S≤H)
    (tang : ∀ x : Vec k 7, extendVec (algebraMap k (Alg k)) (Fin.append x (0 : Vec k 3)) ∈ S)
    (rad : ∀ c : Vec k 7, M *ᵥ c=0 → extendVec (algebraMap k (Alg k)) (Fin.append c (0 : Vec k 3)) ∈ A)
    (pair : SplitQuadricEndpointPair (geometric F) A S H 4) :
    let O := quadricMarkedEndpointOpen (geometric F) A S H 4 (some pair)
    ∃ (l j : Dual k (Vec k 3)) (L : Vec k 7 →ₗ[k] Vec k 3), l≠0 ∧
      (∀ t, l t=0 ↔ geomGrid (pair.first : Set _) (Fin.append (0 : Vec k 7) t)) ∧
      (∀ t, j t=0 ↔ geomGrid (pair.second : Set _) (Fin.append (0 : Vec k 7) t)) ∧
      (∀ x, L (M *ᵥ x)=0) ∧ (∀ t, L (quadricZeroCentreOutputs B t)=l t • t) ∧
      {a | geomGrid O a} = {a : Vec k (7+3) | geomGrid O (Fin.append (0 : Vec k 7) (back a))} := by
  intro O
  let ι := algebraMap k (Alg k)
  obtain ⟨l,nl,eq⟩ := ground_normal pair.first pair.firstHyperplane pair.firstStable
    (fun x ↦ pair.firstNormal (tang x))
  have common (c : Vec k 7) (mc : M *ᵥ c=0) (t : Vec k 3) (lt : l t=0) :
      c ⬝ᵥ quadricZeroCentreOutputs B t=0 := by
    rw [←polar_on_normal F cub M B bh C model]
    apply (map_eq_zero ι).mp
    rw [evalPolar_extension]
    exact pair.firstFactor _ (rad c mc) _ ((eq t).mp lt)
  obtain ⟨L,kill,out⟩ := coordinates_of_common_zero M sym rk B bh
    (quadricZeroCentre_tangentEssential_of_effective size F cub full M sym B C model) l nl common
  have secondTang (x : Vec k 7) : extendVec ι (Fin.append x (0 : Vec k 3))∈pair.second :=
    (show _∈pair.second ⊓ H from pair.sameSection ▸ (show _∈pair.first ⊓ H from
      ⟨pair.firstNormal (tang x),sh (tang x)⟩)).1
  obtain ⟨j,_,eq'⟩ := ground_normal pair.second pair.secondHyperplane pair.secondStable secondTang
  refine ⟨l,j,L,nl,eq,eq',kill,out,?_⟩
  ext y
  let d := front (m:=7) (n:=3) y
  let p := back (m:=7) (n:=3) y
  let x := extendVec ι (Fin.append d (0 : Vec k 3))
  let v := extendVec ι (Fin.append (0 : Vec k 7) p)
  have id : extendVec ι y=x+v := (congrArg (extendVec ι) (show Fin.append d p=y from Fin.append_castAdd_natAdd)).symm.trans (extend_parts d p)
  have first := pair.firstNormal (tang d)
  have hmem := sh (tang d)
  have second : x∈pair.second := secondTang d
  change (extendVec ι y∉H ∧ extendVec ι y∉pair.first ∧ extendVec ι y∉pair.second) ↔ v∉H ∧ v∉pair.first ∧ v∉pair.second
  rw [id,Submodule.add_mem_iff_right _ hmem,Submodule.add_mem_iff_right _ first,Submodule.add_mem_iff_right _ second]

/-- The regular-centre part of the original scalar piece on the actual
three-hyperplane marked open. The ground block is adapted to the first
span and radical. The equation of the exceptional factor descends from
its stability in the marked pair. -/
theorem split_marked_original :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)], 3<Fintype.card k →
      ∀ (F : Poly k (7+3)), F.IsHomogeneous 3 → effective F=10 →
      ∀ (M : Mat k 7), M.IsSymm → M.rank=4 → ∀ (B : Fin 7 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (A S H : Submodule (Alg k) (Vec (Alg k) (7+3))), S≤H →
      (∀ x : Vec k 7, extendVec (algebraMap k (Alg k)) (Fin.append x (0 : Vec k 3)) ∈ S) →
      (∀ c : Vec k 7, M *ᵥ c=0 → extendVec (algebraMap k (Alg k)) (Fin.append c (0 : Vec k 3)) ∈ A) →
      ∀ (pair : SplitQuadricEndpointPair (geometric F) A S H 4) (ψ : AddChar k ℂ), ψ≠1 →
      let O := quadricMarkedEndpointOpen (geometric F) A S H 4 (some pair)
      fitsFifth (fun z : Vec k (10+10) ↦ if geomGrid (sectionVertex (geometric F) H) (front z) then 0 else
        scalarPiece ψ F {a | geomGrid O a} (fun h a u r ↦ u*r*(u+r)≠0 ∧
          quadricCentreCoefficient (back (m:=7) a) (back (m:=7) h) u r ≠0) (front z) (back z)) 3 b := by
  classical
  obtain ⟨b,fit⟩ := fitsFifth_of_marked_factor
  refine ⟨b,?_⟩
  intro k _ _ _ _ size F cub full M sym rk B bh C model A S H sh tang rad pair ψ nt O
  obtain ⟨l,_,L,nl,eq,_,kill,out,cylinder⟩ :=
    split_factor_coordinates size F cub full M sym rk B bh C model A S H sh tang rad pair
  let U := {t : Vec k 3 | geomGrid O (Fin.append (0 : Vec k 7) t)}
  have marked (t : Vec k 3) (on : t∈U) : l t≠0 := fun ht ↦ on.2.1 ((eq t).mp ht)
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k)
    (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  apply (fit k F M sym rk B L l nl kill out C model U marked ψ nt odd).of_norm_le
  intro z
  split_ifs
  · simp
  · apply le_of_eq
    apply congrArg norm
    rw [quadricRegularCentreScalarPiece,cylinder]
    rw [show Fin.append (front (m:=7) (n:=3) (front (m:=10) (n:=10) z)) (back (m:=7) (n:=3) (front (m:=10) (n:=10) z)) = _ from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=7) (n:=3) (back (m:=10) (n:=10) z)) (back (m:=7) (n:=3) (back (m:=10) (n:=10) z)) = _ from Fin.append_castAdd_natAdd]
    unfold scalarPiece
    rfl

end DimensionGrowth.QuadricRegularFactor

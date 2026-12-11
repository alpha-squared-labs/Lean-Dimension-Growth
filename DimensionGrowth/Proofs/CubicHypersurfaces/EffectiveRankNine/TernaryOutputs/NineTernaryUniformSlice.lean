/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryDirectionPairs
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryRegularFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeGenerators
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! The uniform height-layer bound in the ternary alternative of the
twelve-coordinate heavy-quotient reduction. A single exceptional quadratic
is chosen before the box parameters and both direction heights. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

/-- For a single nonzero normal the maximal minors have exactly its
projective height, in every number field. -/
theorem planeHeight_dotKernel {K : Type} [Field K] [NumberField K] {n : ℕ} (a : Vec K n) (nz : a≠0) :
    planeHeight (dotProductEquiv K _ a).ker=Height.mulHeight a := by
  let M : Matrix (Fin 1) (Fin n) K := Matrix.of (fun _ ↦ a)
  have ind : LinearIndependent K M.row := linearIndependent_unique_iff.mpr nz
  have kernels : M.mulVecLin.ker=(dotProductEquiv K _ a).ker := by
    ext w
    change (fun _ : Fin 1 ↦ a ⬝ᵥ w)=0 ↔ a ⬝ᵥ w=0
    exact ⟨fun e ↦ congrFun e 0,fun e ↦ funext (fun _ ↦ e)⟩
  have minor : rowMinor M=a ∘ (Equiv.funUnique (Fin 1) (Fin n)) := funext (fun _ ↦ Matrix.det_fin_one _)
  rw [← kernels,commonKernel_planeHeight M ind,minor,Height.mulHeight_comp_equiv]

/-- Count the actual cubic solutions in a pair of source and normal
height ranges. There is no free arithmetic assumption on the number of
directions. The exceptional polynomial is uniform in the ranges. -/
theorem nineTernary_uniformDirectionSlice (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ), ∀ (G : Poly K 9) (w : Vec ℝ 9) (σ : Equiv.Perm (Fin 9)),
      G.IsHomogeneous 3 → normalWeights G w → (∀ i : Fin 4,1/2<w (σ (Fin.natAdd 5 i))) →
      nineTernaryHeavyPartials G σ → ∃ (Q : Fin 4 → Poly K 3) (P : Poly K 3),
      (∀ i,rename (fun j : Fin 3 ↦ σ (j.castAdd 6)) (Q i)=pderiv (σ (Fin.natAdd 5 i)) G) ∧
      P≠0 ∧ P.IsHomogeneous 2 ∧ P∈Submodule.span K (Set.range Q) ∧
      ∀ B D T J : ℝ,1≤B → 1≤D → 1≤T → T≤D*B^(26/25:ℝ) → 1≤J →
      CardBound {a : Vec K 3 × Vec K 2 × Vec K 4 |
        a.1∈integralBox K 3 (D*B^(26/25:ℝ)) ∧ a.2.1∈integralBox K 2 (D*B^(69/50:ℝ)) ∧
        a.2.2∈integralBox K 4 (D*B^(44/25:ℝ)) ∧ eval (nineTernaryCoordinates σ a.1 a.2.1 a.2.2) G=0 ∧
        eval a.1 P≠0 ∧ T≤Height.mulHeight a.1 ∧ Height.mulHeight a.1≤2*T ∧
        J≤Height.mulHeight (fun i ↦ eval a.1 (Q i)) ∧ Height.mulHeight (fun i ↦ eval a.1 (Q i))≤2*J}
        (C*D^7*B^(1239/125:ℝ)) := by
  classical
  obtain ⟨c,pc,slices⟩ := nineTernary_regularDirectionSlice K
  obtain ⟨A,pA,ranges⟩ := fourTernary_directionPairCount pub quad K
  refine ⟨c*A,mul_pos pc pA,?_⟩
  intro G w σ hom weights high system
  obtain ⟨Q,indep,hQ,output,_⟩ := nineTernaryHeavyPartials_output hom system
  obtain ⟨P,nP,hP,member,base,count⟩ := ranges Q hQ indep
  refine ⟨Q,P,output,nP,hP,member,?_⟩
  intro B D T J big unit ht tu hj
  let frame (z : Point K 3 × Point K 4) := (K ∙ z.1.rep,(dotProductEquiv K _ z.2.rep).ker)
  let I := frame '' ternaryDirectionPairs Q P T J
  have pair := count T J ht hj
  have target : CardBound I (A*min (T^3) (J^(5/2:ℝ))) :=
    ⟨pair.1.image frame,(Nat.cast_le.mpr (Set.ncard_image_le pair.1)).trans pair.2⟩
  have heights : ∀ i∈I,finrank K i.1=1 ∧ T≤planeHeight i.1 ∧ finrank K i.2=3 ∧ J≤planeHeight i.2 := by
    rintro _ ⟨⟨s,p⟩,hz,rfl⟩
    have dim := (dotProductEquiv K _ p.rep).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr p.rep_ne_zero)
    rw [finrank_fin_fun] at dim
    have rep : Height.mulHeight p.rep=p.mulHeight := by
      simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight p.mk_rep
    exact ⟨finrank_span_singleton s.rep_ne_zero,(planeHeight_pointSpan s).symm ▸ hz.1,
      by change finrank K (dotProductEquiv K _ p.rep).ker=3; omega,
      (planeHeight_dotKernel _ p.rep_ne_zero).trans rep ▸ hz.2.2.1⟩
  have total := slices B D T J A big unit ht tu hj pA.le G w σ Q hom weights high output I target heights
  apply total.subset
  rintro ⟨t,v,h⟩ ⟨tl,vm,hh,on,out,tlo,thi,jlo,jhi⟩
  let f (i : Fin 4) := eval t (Q i)
  have nf : f≠0 := fun z ↦ out (base t (fun i ↦ congrFun z i))
  have nt : t≠0 := by
    rintro rfl
    have zero : eval (0 : Vec K 3) P=0 := by
      rw [eval_zero]
      exact hP.coeff_eq_zero (d:=0) (by simp)
    exact out zero
  let s := Projectivization.mk K t nt
  let p := Projectivization.mk K f nf
  obtain ⟨a,as⟩ := Projectivization.exists_smul_eq_mk_rep K t nt
  obtain ⟨b,bp⟩ := Projectivization.exists_smul_eq_mk_rep K f nf
  change (a:K) • t=s.rep at as
  change (b:K) • f=p.rep at bp
  have fibre : s∈ternaryOutputFibre Q p := by
    refine ⟨(a:K)^2/(b:K),div_ne_zero (pow_ne_zero _ a.ne_zero) b.ne_zero,?_⟩
    funext i
    rw [← as,← bp,(hQ i).eval_smul,smul_smul,div_mul_cancel₀ _ b.ne_zero]
    rfl
  have off : s∉hypersurface P := by
    change eval s.rep P≠0
    rw [← as,hP.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ a.ne_zero) out
  have sh : s.mulHeight=Height.mulHeight t := Projectivization.mulHeight_mk _
  have ph : p.mulHeight=Height.mulHeight f := Projectivization.mulHeight_mk _
  have stage : (s,p)∈ternaryDirectionPairs Q P T J :=
    ⟨sh.symm ▸ tlo,sh.symm ▸ thi,ph.symm ▸ jlo,ph.symm ▸ jhi,fibre,off⟩
  have dir : t∈K ∙ s.rep := Submodule.mem_span_singleton.mpr ⟨(a:K)⁻¹,by rw [← as,inv_smul_smul₀ a.ne_zero]⟩
  refine ⟨tl,vm,hh,on,frame (s,p),⟨(s,p),stage,rfl⟩,dir,?_⟩
  change (dotProductEquiv K _ p.rep).ker=(dotProductEquiv K _ f).ker
  ext z
  change p.rep ⬝ᵥ z=0 ↔ f ⬝ᵥ z=0
  rw [← bp,smul_dotProduct,smul_eq_mul,mul_eq_zero]
  simp [b.ne_zero]

end DimensionGrowth

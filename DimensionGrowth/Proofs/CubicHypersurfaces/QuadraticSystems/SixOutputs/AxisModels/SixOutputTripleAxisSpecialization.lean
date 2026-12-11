/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputTripleAxisReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisSpecialization
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisSpecialization
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineBaseRankCriterion
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisDescent

/-! A single collection of tests transfers all marked rank-one points,
their singular lifts, and the absence of the reverse polar on the base. -/
public noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

private theorem markedLiftPointTests {R : Type} [CommRing R] (Q : Fin 6 → Poly R 4) (G : Poly R 4) :
    ∃ S : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈S,φ a=0 ↔ ψ a=0) →
      ∀ (M : NormalForms k 4 6) (N : NormalForms l 4 6),
      (∀ i,map φ (Q i)=M.outputs i) → (∀ i,map ψ (Q i)=N.outputs i) →
      map φ G=M.residual → map ψ G=N.residual → ∀ p : Vec k 4,∃ q : Vec l 4,
      (p≠0 ↔ q≠0) ∧ (M.mapValue p=0 ↔ N.mapValue q=0) ∧
      ((jacobian M.outputs p).rank=1 ↔ (jacobian N.outputs q).rank=1) ∧
      (eval p M.residual=0 ↔ eval q N.residual=0) ∧
      ((∃ a : Vec k 6,(jacobian M.outputs p)ᵀ *ᵥ a+gradientAt M.residual p=0) ↔
        ∃ b : Vec l 6,(jacobian N.outputs q)ᵀ *ᵥ b+gradientAt N.residual q=0) := by
  let J : Matrix (Fin 6) (Fin 4) (Poly R 4) := Matrix.of fun i j ↦ pderiv j (Q i)
  obtain ⟨V,rank⟩ := determinantFrame_rankTests J 1
  obtain ⟨D,lifts⟩ := singularFreeTests Q G
  let A := insert G (((V ∪ D) ∪ Finset.univ.image Q) ∪ Finset.univ.image (X : Fin 4 → Poly R 4))
  obtain ⟨U,transfer⟩ := polynomialFrame_specialization A
  refine ⟨U,?_⟩
  intro k l _ _ _ _ φ ψ same M N old new oldG newG p
  obtain ⟨q,atPoint⟩ := transfer k l φ ψ same p
  have val {E : Type} [Field E] (ρ : R →+* E) (x : Vec E 4) (P : Poly R 4) :
      eval₂ ρ x P=eval x (map ρ P) := (eval_map ..).symm
  have read {E : Type} [Field E] (ρ : R →+* E) (x : Vec E 4) (H : NormalForms E 4 6)
      (h : ∀ i,map ρ (Q i)=H.outputs i) : J.map (eval₂Hom ρ x)=jacobian H.outputs x := by
    ext i j
    change eval₂ ρ x (pderiv j (Q i))=eval x (pderiv j (H.outputs i))
    rw [val,←pderiv_map,h]
  have rankEq := rank k l (eval₂Hom φ p) (eval₂Hom ψ q)
    (fun f hf ↦ atPoint f (by simp [A,hf]))
  rw [read φ p M old,read ψ q N new] at rankEq
  have liftEq := Iff.intro
    (lifts k l φ ψ p q (fun f hf ↦ atPoint f (by simp [A,hf])))
    (lifts l k ψ φ q p (fun f hf ↦ (atPoint f (by simp [A,hf])).symm))
  have residue := atPoint G (Finset.mem_insert_self ..)
  rw [val,oldG,val,newG] at residue
  refine ⟨q,not_congr ?_,?_,rankEq,residue,by simpa only [old,new,oldG,newG] using liftEq⟩
  · rw [_root_.funext_iff,_root_.funext_iff]
    apply forall_congr'
    intro i
    have h := atPoint (X i) (by simp [A])
    change p i=0 ↔ q i=0
    simpa only [eval₂_X] using h
  · rw [_root_.funext_iff,_root_.funext_iff]
    apply forall_congr'
    intro i
    have h := atPoint (Q i) (by simp [A])
    rw [val,old,val,new] at h
    exact h

private theorem mixedOfMarked {k : Type} [Field k] [IsAlgClosed k] (M : NormalForms k 4 6)
    (line : singleLine M.base) (two : (2:k)≠0)
    (marked : ∃ p≠0,M.mapValue p=0 ∧ (jacobian M.outputs p).rank=1) : sixOutputMixedKernel M := by
  apply (sixOutput_mixedKernel_iff_infiniteLevel M line two).mpr
  obtain ⟨p,np,on,rk⟩ := marked
  by_contra! finite
  have lower := (singleLine_finiteLevels_iff_baseRank M line two).mp finite p np on
  omega

private theorem triple_excludes_double {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    (M : NormalForms k 4 6) (triple : sixOutputTripleAxisSystem M) : ¬sixOutputDoubleAxisSystem M := by
  rintro ⟨line,_,_,p,np,on,rk,van,⟨u,kill⟩,w,hw,nw⟩
  have atP := congrArg (fun v : Vec k 4 ↦ w ⬝ᵥ v) kill
  rw [dotProduct_add,dotProduct_transpose_mulVec,singleLine_baseJacobian M line p w on hw,
    dotProduct_zero,zero_add,dotProduct_zero] at atP
  have h := triple.2 p np on rk w hw 1 1
  simp only [one_smul,one_pow,one_mul,cubicMixedAddition M.cubic,eval_polar_eq_dot_gradient,van,zero_add] at h
  change eval w M.residual+w ⬝ᵥ gradientAt M.residual p+p ⬝ᵥ gradientAt M.residual w=eval w M.residual at h
  rw [atP,add_zero] at h
  apply nw
  linear_combination h

/-- In odd characteristic the original triple-root condition transfers on
the same six quadrics and residual, in both directions for universal points. -/
theorem sixOutput_tripleAxis_systemTests :
    NormalSystemTests 4 6 (fun k _ M ↦ (2:k)≠0 ∧ sixOutputTripleAxisSystem M) := by
  intro R _ Q G
  obtain ⟨B,base⟩ := singleLine_finiteOutputTests 6 R Q
  obtain ⟨V,points⟩ := markedLiftPointTests Q G
  obtain ⟨D,doubles⟩ := sixOutput_doubleAxis_systemTests R Q G
  let U := insert (2:R) ((B∪V)∪D)
  refine ⟨U,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new oldG newG ⟨two,shape⟩
  have two' : (2:l)≠0 := by
    have h := not_congr (same 2 (Finset.mem_insert_self ..))
    simp only [map_ofNat] at h
    exact h.mp two
  let : NeZero (2:k) := ⟨two⟩
  let : NeZero (2:l) := ⟨two'⟩
  have source := shape.1.1
  obtain ⟨line,gen,small⟩ := base k l φ ψ (fun f hf ↦ same f (by simp [U,hf])) M N old new
    ⟨source.1,source.2.1,source.2.2.1⟩
  have forward := points k l φ ψ (fun f hf ↦ same f (by simp [U,hf])) M N old new oldG newG
  have backward := points l k ψ φ (fun f hf ↦ (same f (by simp [U,hf])).symm) N M new old newG oldG
  obtain ⟨p,np,on,rk⟩ := source.2.2.2.2.1
  obtain ⟨q,nq,bq,rq,_,_⟩ := forward p
  have marked : ∃ v≠0,N.mapValue v=0 ∧ (jacobian N.outputs v).rank=1 := ⟨q,nq.mp np,bq.mp on,rq.mp rk⟩
  have atEvery (v : Vec l 4) (nv : v≠0) (ov : N.mapValue v=0) (rv : (jacobian N.outputs v).rank=1) :
      eval v N.residual=0 ∧ ∃ b : Vec l 6,(jacobian N.outputs v)ᵀ *ᵥ b+gradientAt N.residual v=0 := by
    obtain ⟨w,n,b,r,z,a⟩ := backward v
    exact ⟨z.mpr (source.2.2.2.2.2 w (n.mp nv) (b.mp ov) (r.mp rv)),
      a.mpr (shape.1.2 w (n.mp nv) (b.mp ov) (r.mp rv))⟩
  refine ⟨two',sixOutput_tripleAxis_of_noDouble N
    ⟨⟨line,gen,small,mixedOfMarked N line two' marked,marked,fun v n b r ↦ (atEvery v n b r).1⟩,
      fun v n b r ↦ (atEvery v n b r).2⟩ ?_⟩
  exact fun h ↦ triple_excludes_double M shape
    (doubles l k ψ φ (fun f hf ↦ (same f (by simp [U,hf])).symm) N M new old newG oldG h)

/-- A bounded-norm element of the original number field preserves the
marked system, the effective dimension and geometric integrality. -/
theorem sixOutput_tripleAxis_certificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ i, integralWidth (F.coeff i : K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → geomNormal g 4 6 sixOutputTripleAxisSystem →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z ≠ 0 →
          geoForm 3 (map ρ F) ∧ effective (map ρ F) = effective g ∧
            geomNormal (map ρ F) 4 6 sixOutputTripleAxisSystem := by
  obtain ⟨D,cert⟩ := normalPresentation_systemCertificate K n 4 6 _ sixOutput_tripleAxis_systemTests
  refine ⟨D,?_⟩
  rintro F T big hom width g geo ⟨M,model,marked⟩
  obtain ⟨z,nz,size,keep⟩ := cert F T big hom width geo M model
  refine ⟨z,nz,size,?_⟩
  intro l _ ρ good
  obtain ⟨integral,eff,N,present,_,transfer⟩ := keep l ρ good
  exact ⟨integral,eff,N,present,(transfer ⟨by norm_num,marked⟩).2⟩

end DimensionGrowth

/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarIsolatedContact
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSimultaneousSliceGraphs

/-! The zero Fourier coefficient of a four-variable affine (2,3) surface
whose projective closure has isolated singularities. Applying Marmon to
the five homogeneous variables counts the affine cone. Every affine point
of the original surface has exactly q−1 nonzero scalar lifts in this cone. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Count one standard affine chart of a homogeneous pair by scalar orbits,
including all points at infinity in a separate summand. -/
theorem fourPolar_coneChart_count {k : Type} [Field k] [Fintype k] {m : ℕ} {Q F : Poly k (m+1)}
    {a b : ℕ} (quad : Q.IsHomogeneous a) (cubic : F.IsHomogeneous b) :
    let S := {x : Vec k (m+1) | eval x Q=0 ∧ eval x F=0}
    let A := {y : Vec k m | eval (Fin.snoc y 1) Q=0 ∧ eval (Fin.snoc y 1) F=0}
    let Z := {x ∈ S | x (Fin.last m)=0}
    S.ncard=(Fintype.card k-1)*A.ncard+Z.ncard := by
  intro S A Z
  let T := {x ∈ S | x (Fin.last m)≠0}
  let U := {t : k | t≠0}
  let lift (u : k × Vec k m) := u.1 • (Fin.snoc (α:=fun _ ↦ k) u.2 1)
  have split : T ∪ Z = S := by ext x;by_cases hz : x (Fin.last m)=0 <;> simp [T,Z,hz]
  have dis : Disjoint T Z := Set.disjoint_left.mpr fun _ mt mz ↦ mt.2 mz.2
  have card : (U ×ˢ A).ncard=T.ncard := by
    apply Set.ncard_congr (fun u _ ↦ lift u)
    · rintro ⟨t,y⟩ ⟨nt,qy,fy⟩
      change t≠0 at nt
      exact ⟨⟨(quad.eval_smul ..).trans (by rw [qy,mul_zero]),(cubic.eval_smul ..).trans (by rw [fy,mul_zero])⟩,
        by simpa only [lift,Pi.smul_apply,smul_eq_mul,Fin.snoc_last,mul_one] using nt⟩
    · rintro ⟨t,x⟩ ⟨s,y⟩ mx _ same
      have ts : t=s := by simpa only [lift,Pi.smul_apply,smul_eq_mul,Fin.snoc_last,mul_one] using congrFun same (Fin.last m)
      subst s
      have n : t≠0 := mx.1
      refine Prod.ext rfl (funext fun i ↦ mul_left_cancel₀ n ?_)
      simpa only [lift,Pi.smul_apply,smul_eq_mul,Fin.snoc_castSucc] using congrFun same i.castSucc
    · intro x hx
      let t := x (Fin.last m)
      let y := t⁻¹ • (x ∘ Fin.castSucc)
      have nt : t≠0 := hx.2
      have rep : Fin.snoc (α:=fun _ ↦ k) y 1=t⁻¹ • x := by
        funext i
        cases i using Fin.lastCases with
        | last => exact (Fin.snoc_last ..).trans (inv_mul_cancel₀ nt).symm
        | cast i => exact Fin.snoc_castSucc ..
      refine ⟨(t,y),⟨nt,?_,?_⟩,?_⟩
      · rw [rep,quad.eval_smul,hx.1.1,mul_zero]
      · rw [rep,cubic.eval_smul,hx.1.2,mul_zero]
      · change t • Fin.snoc y 1=x
        rw [rep,smul_inv_smul₀ nt]
  have units : U.ncard=Fintype.card k-1 := by
    change ({0}:Set k)ᶜ.ncard=Fintype.card k-1
    rw [Set.ncard_compl,Set.ncard_singleton,Nat.card_eq_fintype_card]
  rw [←split,Set.ncard_union_eq dis,←card,Set.ncard_prod,units]

/-- The error of the centered zero coefficient of the actual affine chart
is O(q^(3/2)), uniformly over prime fields and both projective equations. -/
theorem fourPolar_isolatedSurface_zeroFrequency (marmon : Claim.affineCompleteIntersection) :
    ∃ C ≥ (0:ℝ), ∀ (k : Type) [Field k] [Fintype k], Fintype.card k=ringChar k →
      ∀ (Q F : Poly k 5), Q.IsHomogeneous 2 → F.IsHomogeneous 3 →
        dimAtMost (singularCI ![geometric Q,geometric F]) 1 →
        |(({y : Vec k 4 | eval (Fin.snoc y 1) Q=0 ∧ eval (Fin.snoc y 1) F=0}.ncard:ℝ)) -
          residueSize k^2|≤C*residueSize k^(3/2:ℝ) := by
  obtain ⟨c,cone⟩ := marmon 5 2 3 (by decide)
  obtain ⟨d,grid⟩ := finiteFieldConstructible_count 9 5
  let C := max 0 c+max 0 d+1
  have cp : 0≤C := by dsimp [C];positivity
  refine ⟨2*C,by positivity,?_⟩
  intro k _ _ prime Q F quad cubic sing
  let ι := algebraMap k (Alg k)
  let q := geometric Q
  let f := geometric F
  let R := residueSize k
  let S := {x : Vec k 5 | eval x Q=0 ∧ eval x F=0}
  let A := {y : Vec k 4 | eval (Fin.snoc y 1) Q=0 ∧ eval (Fin.snoc y 1) F=0}
  let Z := {x∈S | x (Fin.last 4)=0}
  change |(A.ncard:ℝ)-R^2|≤2*C*R^(3/2:ℝ)
  have cardTwo : 2≤Fintype.card k := Fintype.one_lt_card
  have two : 2≤R := by change (2:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast cardTwo
  have rp : 0<R := by linarith
  have ro : 1≤R := by linarith
  have qh : q.IsHomogeneous 2 := quad.map _
  have fh : f.IsHomogeneous 3 := cubic.map _
  obtain ⟨nq,nf,size⟩ := fourPolar_pairExpected (d:=1) (by decide) qh fh (by decide) sing
  have qdeg := quad.totalDegree (show Q≠0 from fun h ↦ nq (by simp [q,geometric,h]))
  have fdeg := cubic.totalDegree (show F≠0 from fun h ↦ nf (by simp [f,geometric,h]))
  have qtop : atInfinity Q=q := by rw [atInfinity,qdeg,homogeneousComponent_eq_self quad]
  have ftop : atInfinity F=f := by rw [atInfinity,fdeg,homogeneousComponent_eq_self cubic]
  let fs : Fin 2 → Poly k 5 := ![Q,F]
  have top : (fun i ↦ atInfinity (fs i))=![q,f] := by funext i;fin_cases i <;> first | exact qtop | exact ftop
  have source := cone k prime fs 0 (fun i ↦ by fin_cases i <;> simp [fs,qdeg,fdeg]) (by
    change affineDim {x | ∀ i,eval x ((fun j ↦ atInfinity (fs j)) i)=0}=_
    rw [top];simpa [Fin.forall_fin_two] using size) (by rw [top];simpa using sing) (by decide)
  have full : |(S.ncard:ℝ)-R^3|≤c*R^(5/2:ℝ) := by
    simpa [S,fs,Fin.forall_fin_two,R] using source
  let U : Chart (Alg k) 5 := ⟨[q,f,X (Fin.last 4)],[]⟩
  let L : Vec (Alg k) 5 := Pi.single (Fin.last 4) 1
  have nl : L≠0 := by intro zero;simpa [L] using congrFun zero (Fin.last 4)
  have coord : linForm L=X (Fin.last 4) := by simp [L,linForm,Pi.single_apply,ite_mul]
  have bd := fourPolar_isolatedHyperplaneDimension (by decide) qh fh sing L nl
  have carrier : U.carrier=homogeneousSection q f (linForm L) := by ext x;simp [U,Chart.carrier,homogeneousSection,coord]
  have cu : U.bounded 3 := by
    constructor
    · simp [U]
    · intro g hg
      have h : g=q ∨ g=f ∨ g=X (Fin.last 4) := by simpa [U] using hg
      rcases h with rfl|rfl|rfl
      · exact qh.totalDegree_le.trans (by decide)
      · exact fh.totalDegree_le
      · simp
  have zbound := (grid k U.carrier 2 (Chart.complexity_carrier cu)
    (dimAtMost_of_affineDim_le _ (carrier ▸ bd.le))).2
  have equal : {x : Vec k 5 | geomGrid U.carrier x}=Z := by
    ext x
    change (extendVec ι x∈U.carrier) ↔ ((eval x Q=0 ∧ eval x F=0) ∧ x (Fin.last 4)=0)
    rw [carrier,coord]
    have eq (g : Poly k 5) : eval (extendVec ι x) (geometric g)=ι (eval x g) := (MvPolynomial.map_eval ι x g).symm
    simp [homogeneousSection,q,f,eq,extendVec,ι,and_assoc]
  rw [equal] at zbound
  have count : (S.ncard:ℝ)=(R-1)*A.ncard+Z.ncard := by
    have relation := fourPolar_coneChart_count quad cubic
    change S.ncard=(Fintype.card k-1)*A.ncard+Z.ncard at relation
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1≤Fintype.card k),Nat.cast_one,R,residueSize] using
      congrArg (Nat.cast : ℕ → ℝ) relation
  have larger : R^2≤R^(5/2:ℝ) := by
    rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le ro (by norm_num)
  have guard : R*R^(3/2:ℝ)=R^(5/2:ℝ) := by rw [mul_comm,←Real.rpow_add_one rp.ne'];norm_num
  apply le_of_mul_le_mul_left (a:=R-1) _ (by linarith)
  calc
    (R-1)*|(A.ncard:ℝ)-R^2| = |((S.ncard:ℝ)-R^3)+(R^2-Z.ncard)| := by
      rw [←abs_of_nonneg (by linarith : 0≤R-1),←abs_mul,count];congr 1;ring
    _ ≤ c*R^(5/2:ℝ)+(R^2+(Z.ncard:ℝ)) := (abs_add_le ..).trans (add_le_add full
      ((abs_sub ..).trans_eq (by rw [abs_of_nonneg (by positivity : 0≤R^2),abs_of_nonneg (Nat.cast_nonneg _)])))
    _ ≤ C*R^(5/2:ℝ) := by
      have hz : (Z.ncard:ℝ)≤max 0 d*R^(5/2:ℝ) := zbound.trans
        ((mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg R)).trans (mul_le_mul_of_nonneg_left larger (le_max_left ..)))
      have hc := mul_le_mul_of_nonneg_right (le_max_right 0 c) (Real.rpow_nonneg rp.le (5/2))
      dsimp only [C];linarith
    _ ≤ (R-1)*(2*C*R^(3/2:ℝ)) := by
      rw [←guard]
      nlinarith [mul_le_mul_of_nonneg_right two (mul_nonneg cp (Real.rpow_nonneg rp.le (3/2)))]

end DimensionGrowth

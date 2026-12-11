/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryFullEndpoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryRadialScalars

/-! On a nonzero radial displacement the actual nonopposite scalar term
of the nine-variable cubic reduces to a complete sum on one rational
line. No endpoint is removed, including when the output covector is zero. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
private theorem rationalRadialInput (M : NormalForms (Alg k) 3 6) (H : Vec k 3 → Vec k 6)
    (out : ∀ x, extendVec (algebraMap k (Alg k)) (H x)=M.mapValue (extendVec (algebraMap k (Alg k)) x))
    {x p : Vec k 3} (np : p≠0) (b r a : k) (ns : b+r≠0)
    (eq : b • H x+r • H (x+p)= -(a • H p)) : ∃ t : k, x=t • p := by
  let φ := algebraMap k (Alg k)
  let E (x : Vec k 3) := extendVec φ x
  obtain ⟨j,nj⟩ := Function.ne_iff.mp np
  change p j≠0 at nj
  have ne : E p≠0 := fun h ↦ (map_ne_zero φ).mpr nj (congrFun h j)
  have add : E x+E p=E (x+p) := by ext; simp [E,extendVec]
  have rel : φ b • M.mapValue (E x)+φ r • M.mapValue (E x+E p)= -(φ a) • M.mapValue (E p) := by
    rw [add,←out,←out,←out]
    funext i
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,extendVec,map_mul,map_add,map_neg,neg_mul]
      using congrArg φ (congrFun eq i)
  obtain ⟨s,line⟩ := sixTernary_radial_input M ne _ _ _ (by rw [←map_add]; exact (map_ne_zero φ).mpr ns) rel
  have coeff : φ (x j/p j)=s := by
    rw [map_div₀,div_eq_iff (by exact (map_ne_zero φ).mpr nj)]
    exact congrFun line j
  refine ⟨x j/p j,funext fun i ↦ φ.injective ?_⟩
  change φ (x i)=φ ((x j/p j)*p i)
  rw [map_mul,coeff]
  exact congrFun line i

/-- On a radial frequency at a nonzero normal displacement, the original
scalar piece is at most (10q^5) provided at least one of the displayed
two coefficients is nonzero. The test includes the residual cubic on
the chosen rational normal complement. -/
theorem sixTernary_radialPhase [NeZero (2:k)] (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (e : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : NormalForms (Alg k) 3 6)
    (H : Vec k 3 → Vec k 6) (G : Vec k 3 → k)
    (out : ∀ x, extendVec (algebraMap k (Alg k)) (H x)=M.mapValue (extendVec (algebraMap k (Alg k)) x))
    (form : ∀ a x, eval (e.symm (a,x)) F=dot a (H x)+G x) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h l : Vec k 9) (a : k) :
    let p := (e h).2
    let c := (e h).1
    let w := tangentCovector e l
    p≠0 → normalCovector e l=a • H p →
    dot c (H p)+G p≠0 ∨ dot w p-a*G p≠0 →
    ‖scalarPiece ψ F Set.univ (fun _ _ b r ↦ b*r*(b+r)≠0) h l‖≤10*residueSize k^5 := by
  intro p c w np aligned off
  let φ := algebraMap k (Alg k)
  let u := dot c (H p)+G p
  let v := dot w p-a*G p
  have nonzero : H p≠0 := by
    intro zero
    have hz := out p
    rw [zero,show extendVec (algebraMap k (Alg k)) (0:Vec k 6)=0 by ext; simp [extendVec]] at hz
    have ep := (sixTernary_mapValue_zero M _).mp hz.symm
    exact np (funext fun i ↦ φ.injective ((congrFun ep i).trans φ.map_zero.symm))
  have quadratic (t : k) : H (t • p)=t^2 • H p := by
    have base : extendVec φ (t • p)=φ t • extendVec φ p := by ext; simp [extendVec]
    have eq := out (t • p)
    rw [show extendVec (algebraMap k (Alg k)) (t • p)=_ from base,M.quadraticValue_scale,←out] at eq
    exact funext fun i ↦ φ.injective (by simpa [extendVec] using congrFun eq i)
  have cubic (t : k) : G (t • p)=t^3*G p := by
    have transverse (x : Vec k 3) : eval (e.symm (0,x)) F=G x := by simpa [dot] using form 0 x
    rw [←transverse,←transverse]
    have mul : e.symm (0,t • p)=t • e.symm (0,p) := by
      rw [←map_smul]; congr 1; exact Prod.ext (smul_zero ..).symm rfl
    rw [mul,hom.eval_smul]
  let term (b r : k) (x : Vec k 3) : ℂ := if b*r*(b+r)≠0 ∧ b • H x+r • H (x+p)= -(a • H p)
    then ψ (b*G x+r*(dot c (H (x+p))+G (x+p))+dot w x) else 0
  let line : k ↪ Vec k 3 := ⟨(· • p),smul_left_injective k np⟩
  have restrict (b r : k) : (∑ x,term b r x)=∑ t : k,term b r (t • p) := by
    calc
      _ = ∑ x∈Finset.univ.map line, term b r x := (Finset.sum_subset (Finset.subset_univ _) fun x _ away ↦ by
        apply ite_eq_right
        intro hit
        obtain ⟨t,eq⟩ := rationalRadialInput M H out np b r a (right_ne_zero_of_mul hit.1) hit.2
        exact away (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,eq.symm⟩)).symm
      _ = _ := by rw [Finset.sum_map]; rfl
  have scalar (b r t : k) : term b r (t • p) =
      if b*r*(b+r)≠0 ∧ b*t^2+r*(t+1)^2= -a then ψ (r*(t+1)^2*u+t*v) else 0 := by
    have move : t • p+p=(t+1) • p := by rw [add_smul,one_smul]
    have test : b • H (t • p)+r • H (t • p+p) = -(a • H p) ↔ b*t^2+r*(t+1)^2= -a := by
      rw [move,quadratic,quadratic,smul_smul,smul_smul,←add_smul,←neg_smul]
      exact (smul_left_injective k nonzero).eq_iff
    simp only [term,test]
    split_ifs with ok
    · apply congrArg ψ
      rw [move,quadratic,cubic,cubic]
      change b*(t^3*G p)+r*(c ⬝ᵥ (t+1)^2 • H p+(t+1)^3*G p)+w ⬝ᵥ t • p = _
      rw [dotProduct_smul,dotProduct_smul]
      change b*(t^3*G p)+r*((t+1)^2*dot c (H p)+(t+1)^3*G p)+t*dot w p =
        r*(t+1)^2*(dot c (H p)+G p)+t*(dot w p-a*G p)
      linear_combination (t*G p)*ok.2
    · rfl
  have total : (∑ b, ∑ r, ∑ x,term b r x)=∑ t, sixTernaryRadialSlice ψ a u v t := by
    simp_rw [restrict,scalar]
    unfold sixTernaryRadialSlice
    conv_lhs => arg 2; intro b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
  have raw := normalPair_sumCoordinates F e H G form ψ nt h l
  dsimp only at raw
  rw [aligned] at raw
  change _ = (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^6*(∑ b,∑ r,∑ x,term b r x) at raw
  rw [raw,total,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
  have q : (Fintype.card k:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have factor : (Fintype.card k:ℝ)⁻¹^2*(Fintype.card k:ℝ)^6=(Fintype.card k:ℝ)^4 := by field_simp
  rw [factor]
  exact (mul_le_mul_of_nonneg_left (sixTernary_radialScalarSum ψ nt a u v off) (by positivity)).trans_eq
    (by dsimp only [residueSize]; ring)

end DimensionGrowth

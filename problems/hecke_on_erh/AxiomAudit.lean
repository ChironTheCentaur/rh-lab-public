import HeckeOnERH

-- Core Eisenstein PID, ideal Euler products, continuation, and cyclotomic d | 6
#print axioms HeckeOnERH.isPrincipalIdealRing_O
#print axioms HeckeOnERH.card_units_O
#print axioms HeckeOnERH.hasSum_LFunction_ideals
#print axioms HeckeOnERH.LFunction_eq_tsum_ideals
#print axioms HeckeOnERH.LFunction_trivCharacter_eq_dedekindZeta
#print axioms HeckeOnERH.hasProd_ideal_eulerProduct
#print axioms HeckeOnERH.exp_tsum_ideal_eulerProduct
#print axioms HeckeOnERH.norm_dedekindZeta_product_ge_one
#print axioms HeckeOnERH.isDedekindZeta_ne_zero_of_one_le_re
#print axioms HeckeOnERH.hasProd_LFunction
#print axioms HeckeOnERH.LFunction_ne_zero_of_one_lt_re
#print axioms HeckeOnERH.differentiableOn_LFunctionCont
#print axioms HeckeOnERH.isDedekindZeta_K
#print axioms HeckeOnERH.isDedekindZeta_ne_zero_of_ERH
#print axioms HeckeOnERH.LFunction_ne_zero_of_ERH_of_factorization
#print axioms HeckeOnERH.LFunction_ne_zero_of_ERH_principal
#print axioms HeckeOnERH.cyclotomic_local_euler_factor
#print axioms HeckeOnERH.idealChar_normChar
#print axioms HeckeOnERH.chi2_eval_ramified_three
#print axioms HeckeOnERH.chi3_eval_two
#print axioms HeckeOnERH.chi6_eval_seven
#print axioms HeckeOnERH.neg_zeta3_order_six
#print axioms HeckeOnERH.LFunction_ne_zero_of_ERH_order2
#print axioms HeckeOnERH.LFunction_ne_zero_of_ERH_order3
#print axioms HeckeOnERH.LFunction_ne_zero_of_ERH_order6
#print axioms HeckeOnERH.LFunction_ne_zero_of_ERH_all_divisors_of_six

-- Cubic reciprocity, supplements, and ramified-at-3 cubic Kummer ERH
#print axioms HeckeOnERH.CubicReciprocity.cubicRes_reciprocity
#print axioms HeckeOnERH.CubicSupplements.cubicJacobi_eq_of_modEq_nine_mul
#print axioms HeckeOnERH.CubicKummerERH.LFunction_ne_zero_of_ERH_cubicHeckeChar

-- Complete squarefree cubic Kummer ERH (including unramified-at-3 conductors)
#print axioms HeckeOnERH.CubicUnramifiedERH.isSquarefreeNonCube_iff_ramified_or_unramified
#print axioms HeckeOnERH.CubicUnramifiedERH.isInducedBy_cubicHeckeChar_cubicHeckeCharPrim
#print axioms HeckeOnERH.CubicUnramifiedERH.local_euler_factor_cubicKummer_unramified
#print axioms HeckeOnERH.CubicUnramifiedERH.LFunction_ne_zero_of_ERH_cubicHeckeCharPrim
#print axioms HeckeOnERH.CubicUnramifiedERH.LFunction_ne_zero_of_ERH_cubicHeckeChar_unram
#print axioms HeckeOnERH.CubicUnramifiedERH.LFunction_ne_zero_of_ERH_all_squarefree_cubic
#print axioms HeckeOnERH.CubicUnramifiedERH.isUnramifiedCubicConductor_seven_add_three_ω
#print axioms HeckeOnERH.CubicUnramifiedERH.isUnramifiedCubicConductor_neg_eight_sub_nine_ω

-- Elementary Eisenstein quadratic reciprocity, 2-supplement, and modulus 4*c character
#print axioms HeckeOnERH.QuadraticReciprocity.quadRes_two
#print axioms HeckeOnERH.QuadraticReciprocity.quadRes_reciprocity
#print axioms HeckeOnERH.QuadraticReciprocity.quadJacobi_reciprocity_of_not_associated
#print axioms HeckeOnERH.QuadraticReciprocity.quadJacobi_eq_of_modEq_four_mul
#print axioms HeckeOnERH.QuadraticReciprocity.quadHeckeChar_residue_pow_two
#print axioms HeckeOnERH.QuadraticReciprocity.isInducedBy_quadHeckeChar_quadHeckeCharPrim

-- Complete squarefree quadratic Kummer ERH (ramified & unramified at 2)
#print axioms HeckeOnERH.QuadraticKummerERH.isInducedBy_quadHeckeChar_primQuadChar
#print axioms HeckeOnERH.QuadraticKummerERH.local_euler_factor_quadKummer
#print axioms HeckeOnERH.QuadraticKummerERH.LFunction_ne_zero_of_ERH_quadHeckeChar
#print axioms HeckeOnERH.QuadraticKummerERH.LFunction_ne_zero_of_ERH_quadHeckeChar_self
#print axioms HeckeOnERH.QuadraticKummerERH.isSquarefreeNonSquare_of_prime
#print axioms HeckeOnERH.QuadraticKummerERH.isSquarefreeNonSquare_two_mul_odd_prime
#print axioms HeckeOnERH.QuadraticKummerERH.isSquarefreeNonSquare_neg_three_add_four_ω
#print axioms HeckeOnERH.QuadraticKummerERH.isSquarefreeNonSquare_nine_add_eight_ω

-- Sextic compositum and full d | 6 Kummer ERH (all squarefree (c₂, c₃) & pure sextic K(c^{1/6}))
#print axioms HeckeOnERH.SexticKummerERH.idealChar_charMul
#print axioms HeckeOnERH.SexticKummerERH.isInducedBy_charMul
#print axioms HeckeOnERH.SexticKummerERH.irreducible_quadPolyOver
#print axioms HeckeOnERH.SexticKummerERH.local_euler_factor_compositum
#print axioms HeckeOnERH.SexticKummerERH.LFunction_ne_zero_of_ERH_sextic_all
#print axioms HeckeOnERH.SexticKummerERH.LFunction_ne_zero_of_ERH_pure_sextic
#print axioms HeckeOnERH.SexticKummerERH.isSquarefreeNonCube_of_prime
#print axioms HeckeOnERH.SexticKummerERH.LFunction_ne_zero_of_ERH_pure_sextic_prime

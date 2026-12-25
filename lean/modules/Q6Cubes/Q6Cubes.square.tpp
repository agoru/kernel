-- T++ 0.1
module Q6Cubes
uses Q6Colour, Q6Levels5

-- # The frame of the cubes: the square at every ordered pair, the frame, and a theorem read at it
--
-- Over `Q6Colour`, whose closed ties are the law's rules at the frame of the cubes `(x^3, y^3, z^3)`, and `Q6Levels5`,
-- whose vertex is read at that frame here. Nothing here is assumed.
--
-- At the square law a frame lists, for every rule that names a letter, the closed tie written before that is that rule
-- with each letter read as its word: the nesting at the cubes (`colour_N12_<a>`, `colour_N23_<a>`), the cube clauses in
-- front and behind (`colour_F_<b><a>`, `colour_B_<b><a>`) of `Q6Colour`, and the square at every ordered pair of letters,
-- in front and behind (`colour_SF_<p>_<q>`, `colour_SB_<p>_<q>`): two in each direction are in `Q6Colour`, the other four
-- here, by the two read one after the other and read the other way. The emitter checks that each is the image of its
-- rule, and writes the frame's list here. A theorem read at the frame is applied at those ties alone: its letters are the
-- three cubes, and each rule it names is passed as its image. So the theorem at the frame is a substitution instance of a
-- closed tie at those ties: no map on words is written, and no word but the three cubes is read.
--
-- * **The vertex at the cubes** (`theta_YP_XT_cube`, `theta_YP_ZTp_cube`): the vertex of `Q6Levels5` read at the frame
--   `cube`, one application of the theorem at the letters.

section The square at the frame of the cubes at every ordered pair, from the two of Q6Colour

ties
  -- the square `(xxx)^6 ~ (zzz)^6` at the frame of the cubes, in front of every word: `colour_SF_x_y` then `colour_SF_y_z`
  (colour_SF_x_z): W in Word : [[x x x] [x x x] [[x x x] [x x x] [[x x x] [x x x] W]]] ~ [[z z z] [z z z] [[z z z] [z z z] [[z z z] [z z z] W]]]
  -- the square `(yyy)^6 ~ (xxx)^6` at the frame of the cubes, in front of every word: `colour_SF_x_y` read the other way
  (colour_SF_y_x): W in Word : [[y y y] [y y y] [[y y y] [y y y] [[y y y] [y y y] W]]] ~ [[x x x] [x x x] [[x x x] [x x x] [[x x x] [x x x] W]]]
  -- the square `(zzz)^6 ~ (yyy)^6` at the frame of the cubes, in front of every word: `colour_SF_y_z` read the other way
  (colour_SF_z_y): W in Word : [[z z z] [z z z] [[z z z] [z z z] [[z z z] [z z z] W]]] ~ [[y y y] [y y y] [[y y y] [y y y] [[y y y] [y y y] W]]]
  -- the square `(zzz)^6 ~ (xxx)^6` at the frame of the cubes, in front of every word: `colour_SF_x_z` read the other way
  (colour_SF_z_x): W in Word : [[z z z] [z z z] [[z z z] [z z z] [[z z z] [z z z] W]]] ~ [[x x x] [x x x] [[x x x] [x x x] [[x x x] [x x x] W]]]
  -- the square `(xxx)^6 ~ (zzz)^6` at the frame of the cubes, behind every word: `colour_SB_x_y` then `colour_SB_y_z`
  (colour_SB_x_z): W in Word : [[[W [x x x] [x x x]] [x x x] [x x x]] [x x x] [x x x]] ~ [[[W [z z z] [z z z]] [z z z] [z z z]] [z z z] [z z z]]
  -- the square `(yyy)^6 ~ (xxx)^6` at the frame of the cubes, behind every word: `colour_SB_x_y` read the other way
  (colour_SB_y_x): W in Word : [[[W [y y y] [y y y]] [y y y] [y y y]] [y y y] [y y y]] ~ [[[W [x x x] [x x x]] [x x x] [x x x]] [x x x] [x x x]]
  -- the square `(zzz)^6 ~ (yyy)^6` at the frame of the cubes, behind every word: `colour_SB_y_z` read the other way
  (colour_SB_z_y): W in Word : [[[W [z z z] [z z z]] [z z z] [z z z]] [z z z] [z z z]] ~ [[[W [y y y] [y y y]] [y y y] [y y y]] [y y y] [y y y]]
  -- the square `(zzz)^6 ~ (xxx)^6` at the frame of the cubes, behind every word: `colour_SB_x_z` read the other way
  (colour_SB_z_x): W in Word : [[[W [z z z] [z z z]] [z z z] [z z z]] [z z z] [z z z]] ~ [[[W [x x x] [x x x]] [x x x] [x x x]] [x x x] [x x x]]
proof
  (colour_SF_x_z) tie_trans(colour_SF_x_y(W), colour_SF_y_z(W))
  (colour_SF_y_x) tie_back(colour_SF_x_y(W))
  (colour_SF_z_y) tie_back(colour_SF_y_z(W))
  (colour_SF_z_x) tie_back(colour_SF_x_z(W))
  (colour_SB_x_z) tie_trans(colour_SB_x_y(W), colour_SB_y_z(W))
  (colour_SB_y_x) tie_back(colour_SB_x_y(W))
  (colour_SB_z_y) tie_back(colour_SB_y_z(W))
  (colour_SB_z_x) tie_back(colour_SB_x_z(W))

frame cube: [x x x], [y y y], [z z z]
  image tie_N12_x := colour_N12_x
  image tie_N23_x := colour_N23_x
  image tie_N12_y := colour_N12_y
  image tie_N23_y := colour_N23_y
  image tie_N12_z := colour_N12_z
  image tie_N23_z := colour_N23_z
  image tie_F_yxxx := colour_F_yx
  image tie_F_zxxx := colour_F_zx
  image tie_F_xyyy := colour_F_xy
  image tie_F_zyyy := colour_F_zy
  image tie_F_xzzz := colour_F_xz
  image tie_F_yzzz := colour_F_yz
  image tie_B_yxxx := colour_B_yx
  image tie_B_zxxx := colour_B_zx
  image tie_B_xyyy := colour_B_xy
  image tie_B_zyyy := colour_B_zy
  image tie_B_xzzz := colour_B_xz
  image tie_B_yzzz := colour_B_yz
  image tie_SF_x_y := colour_SF_x_y
  image tie_SF_x_z := colour_SF_x_z
  image tie_SF_y_x := colour_SF_y_x
  image tie_SF_y_z := colour_SF_y_z
  image tie_SF_z_x := colour_SF_z_x
  image tie_SF_z_y := colour_SF_z_y
  image tie_SB_x_y := colour_SB_x_y
  image tie_SB_x_z := colour_SB_x_z
  image tie_SB_y_x := colour_SB_y_x
  image tie_SB_y_z := colour_SB_y_z
  image tie_SB_z_x := colour_SB_z_x
  image tie_SB_z_y := colour_SB_z_y

section The vertex read at the frame of the cubes: one application of the theorem at the letters

ties
  -- the vertex `yyy.P ~ xxx.T` at the frame of the cubes `(x^3, y^3, z^3)`, in every context `U W`: `theta_YP_XT` read at the frame `cube`, each rule it names at its image there
  (theta_YP_XT_cube): U, W in Word : [[y y y] [y y y] [[y y y] [x x x] [[x x x] [x x x] [[x x x] [x x x] [[x x x] U W]]]]] ~ [[x x x] [x x x] [[x x x] [x x x] [[x x x] [x x x] [[y y y] [y y y] [[y y y] U W]]]]]
  -- the vertex `yyy.P ~ zzz.T'` at the frame of the cubes `(x^3, y^3, z^3)`, in every context `U W`: `theta_YP_ZTp` read at the frame `cube`, each rule it names at its image there
  (theta_YP_ZTp_cube): U, W in Word : [[y y y] [y y y] [[y y y] [x x x] [[x x x] [x x x] [[x x x] [x x x] [[x x x] U W]]]]] ~ [[z z z] [z z z] [[z z z] [y y y] [[y y y] [y y y] [[x x x] [x x x] [[x x x] U W]]]]]
proof
  (theta_YP_XT_cube) at(cube, theta_YP_XT, U, W)
  (theta_YP_ZTp_cube) at(cube, theta_YP_ZTp, U, W)

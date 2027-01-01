/* For the builds of AdaMutant (adamutant.toml), which calls a C function at
   each place that it mutates. In a ghost package, GNAT puts "___ghost_" before
   the name of an imported function, even that of a C function. Wherever
   something asks for that name, this gives it to AdaMutant's function. */
PROVIDE (___ghost_adamutant_schemata_active = adamutant_schemata_active);
